"""Transport and isolation fixture. No LLM is loaded; all fixture actions scripted."""
import json
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from threading import Thread
import unittest
from qualify_local import LocalClient, run_episode, parse_action, freeze, ARMS, prepare_bank
from transfer import term, generating_certificate, verify, bm_steps

class Handler(BaseHTTPRequestHandler):
    seen=[]
    def log_message(self,*args): pass
    def respond(self,obj):
        data=json.dumps(obj).encode();self.send_response(200);self.send_header('Content-Type','application/json');self.send_header('Content-Length',str(len(data)));self.end_headers();self.wfile.write(data)
    def do_GET(self):
        if self.path=='/v1/models':self.respond({'data':[{'id':'fixture-only'}]})
        else:self.send_error(404)
    def do_POST(self):
        if self.path!='/v1/chat/completions':self.send_error(404);return
        body=json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        state=json.loads(body['messages'][-1]['content']);self.seen.append(state)
        assert set(state)=={'allowed','observed','cap','calls_left','completion_tokens_left','last_result'}
        assert len(state['observed']) in range(8,65,4)
        # Scripted sequence: 2^n. Test both rejected-candidate repair and fit tool roundtrip.
        last=state['last_result'];allowed=state['allowed']
        if last['status']=='start':
            a={'action':'fit'} if 'fit' in allowed else {'action':'submit','c':[1,-3]}
        elif last['status']=='candidate':a={'action':'submit','c':last['c']}
        else:a={'action':'submit','c':[1,-2]}
        self.respond({'choices':[{'message':{'content':json.dumps(a)}}],'usage':{'prompt_tokens':100,'completion_tokens':min(10,body['max_tokens'])}})

class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.http=ThreadingHTTPServer(('127.0.0.1',0),Handler);cls.thread=Thread(target=cls.http.serve_forever,daemon=True);cls.thread.start()
        cls.url='http://127.0.0.1:'+str(cls.http.server_port)+'/v1'
        rows=[[(1,0,2)]];seq=[term(rows,n) for n in range(64)]
        cls.row={'rows':rows,'prefix':seq,'id':'fixture','family':'fixture','order':1,'coefficients':['1','-2']}
    @classmethod
    def tearDownClass(cls):cls.http.shutdown();cls.http.server_close();cls.thread.join()
    def client(self):return LocalClient(self.url,'fixture-only',2)
    def test_preflight(self):self.assertEqual(self.client().preflight(),['fixture-only'])
    def test_wrong_model(self):
        with self.assertRaises(ValueError):LocalClient(self.url,'inkling-not-present',2).preflight()
    def test_nonloopback(self):
        for u in ('http://8.8.8.8/v1','https://127.0.0.1/v1','http://127.0.0.1/v2','http://localhost/v1'):
            with self.assertRaises(ValueError):LocalClient(u,'fixture-only',2)
    def test_bare_no_retry(self):
        r=run_episode(self.row,([],[]),'bare',self.client());self.assertEqual((r['ok'],r['model_calls'],r['verifier_calls']),(False,1,1))
    def test_verify_retry(self):
        r=run_episode(self.row,([],[]),'verify',self.client());self.assertEqual((r['ok'],r['model_calls'],r['verifier_calls']),(True,2,2))
    def test_fit_roundtrip(self):
        r=run_episode(self.row,([],[]),'fit',self.client());self.assertEqual((r['ok'],r['model_calls'],r['fit_calls'],r['verifier_calls']),(True,2,1,1))
    def test_token_cap(self):
        r=run_episode(self.row,([],[]),'verify',self.client(),max_tokens=5,per_call=512);self.assertEqual((r['model_calls'],r['completion_tokens'],r['ok']),(1,5,False))
    def test_actions(self):
        for raw in ('{"action":"fit"}','{"action":"submit","c":[1,2.0]}','{"action":"submit","c":[1,"1e100000000"]}','{"action":"submit","c":[1,"1/0"]}','{"action":"observe","extra":1}','{"action":"submit","c":[1,0]}'):
            with self.assertRaises((ValueError,ZeroDivisionError)):parse_action(raw,'bare')
    def test_retrieval_empty_bank(self):
        class Script:
            def __init__(self):self.i=0
            def chat(self,msgs,cap,seed):
                state=json.loads(msgs[-1]['content']);self.i+=1
                if self.i==1:a={'action':'retrieve'}
                else:
                    assert state['last_result']['status']=='no_candidate';a={'action':'submit','c':[1,-2]}
                return json.dumps(a),100,10,0.1
        r=run_episode(self.row,([],[]),'retrieve',Script());self.assertTrue(r['ok']);self.assertEqual(r['retrieval_calls'],1)
    def test_fresh_fixture(self):
        rows=freeze([],1);self.assertEqual(len(rows),4);self.assertEqual(len({tuple(r['prefix']) for r in rows}),4)
        for r in rows:self.assertTrue(verify(generating_certificate(r['rows']),r['order'],[int(x) for x in r['coefficients']]))

if __name__=='__main__':unittest.main(verbosity=2)
