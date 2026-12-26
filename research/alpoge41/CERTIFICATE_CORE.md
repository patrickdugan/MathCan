# ALPOGE-41: certificate core for recursive sign isolation

## Status and mathematical trust boundary

This is the first formalization slice of SKOLEM_ISOLATION.md. CertificateCore.lean uses only Std and the repository Lean v4.35.0 toolchain. It contains nine general theorem declarations and eight concrete admission/rejection declarations, with no sorry or additional axioms in the source. Local Lean/lake are unavailable, so the new declarations have not yet been kernel checked at the time of registration. The workflow must compile the entire file and accept exactly the 17 axiom reports, allowing only propext, Classical.choice and Quot.sound. Earlier isolation head e9efdd893443a0132bac99694ff7d5f5a953b72a passed hosted workflows 48227693881, 48227702620 and 48227702589; that does not certify these new declarations.

### Scaled sign window

Up f B a b is the premise that B*f(k)<=f(k+1) for every k in [a,b). For positive integer B, nonnegative and strictly positive values propagate forward under Up. Thus a negative value at b forces all earlier values negative, a positive value at a forces all later values positive, and zero at both endpoints forces all values in the window zero. The endpoints_sound theorem states this conditional claim. Reversing the sign of f converts the decreasing direction to the increasing case; orientSign reverses the claim accordingly.

The finite executable checkWindow verifies positive B, ordered endpoints, every oriented scaled step via scanUp, and the endpoint predicate. window_sound states soundness at every index in the inclusive window. This is a linear reference checker. It does not yet use compressed child sign partitions or dominance certificates to discharge Up, and it must not be run over the enormous indices from the previous stress experiment.

scaled_cross proves the division-free algebraic identity y*w-x*(B*w)=(y-B*x)*w. The next compressed certificate must tie each child sequence to the scaled difference of the parent and certify interval coverage and boundary membership. The present core does not parse the solver's output.

### Rounded product

Encloses S l u x d is the pair of natural-number inequalities l*d<=S*x<=u*d. For d>0 it is a rational enclosure of S*x/d. Given enclosures of two nonnegative rationals at scale S>0, checkProduct tests L*S<=l1*l2 and u1*u2<=U*S. The theorem product_sound composes the input enclosures into an enclosure of their product at the same scale. This checks conservative outward rounding without trusting a division implementation. The checker does not itself validate the input enclosure provenance; its soundness theorem explicitly takes those premises. The mathematical rational interpretation requires positive denominators.

checkIntervalSign accepts a strictly negative upper bound, strictly positive lower bound, or the exact singleton [0,0], subject to ordered endpoints. interval_sign_sound states the sign conclusion for an integer known to lie in the interval. The signed rational summation, positive denominator bridge, base ratio enclosure, binary exponentiation trace, dominance certificate and recursive coverage remain to be formalized. No end-to-end certification of the large crossings is claimed.

## Replay

Run from this directory:

    python3 certificate_replay.py > /tmp/certificate.json
    diff -u certificate_receipt.json /tmp/certificate.json

Local Python 3.13.5 reference replay:
- 70,290 arbitrary finite-window candidates, 368 accepted, with all 1,414 accepted-window pointwise signs checked.
- 35,100 windows in exact two-exponential sequences, 26,708 accepted with all their signs checked directly. These are independent arithmetic fixtures, not traces exported by skolem_isolation.py.
- 3,645 rounded products checked against exact Fraction arithmetic; 5,850 deliberately inward-rounded endpoint mutations rejected.
- 243 signed interval candidates, 21 accepted and checked pointwise; six explicit negative controls rejected.
- No held confirmation data or model training.

The source and local receipt are intended for remote Git blob verification. This replay tests independent Python versions of the admission predicates, not the Lean kernel or the production solver's emitted traces. The new workflow also retains all previous replay and Lean gates. The existing bootstrap and checkout references remain mutable.

## Follow-on gate

Implement a compact proof object whose nodes establish a base-ratio enclosure, a rounded multiplication, a signed sum sign, a verified scaled-difference child interval and endpoint claims. Compose child windows into an ordered, gap-free parent partition. Prove the dominance bound and bind the normalized lanes to the original input. Export and independently check traces from the existing isolation solver, including the largest close-base crossing and forced abstentions. Do not replace the scan with an unproved Boolean assertion.

Original archive access remains unavailable in the local runtime (DNS lookups returned no addresses); the original source audit is still 0/41. Root, research and research/alpoge41 AGENTS.md lookups returned 404. No root toolchain changes or third-party source redistribution.
