import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A conditional bridge from IX-28 archived mass/state-error ledgers to
projector probability. Unnormalized two-coordinate geometry; no numerical
transcendental evaluation. Source ledger custody is checked by the replay.
The provenance of the state norm and mass estimates is an upstream obligation. -/
namespace CertNum01.IX28

private theorem sqMono (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := ha.trans h
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb ha)]

private theorem leFromSq (a b : ℝ) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra! hn
  have hp : 0 < a - b := sub_pos.mpr hn
  have hs : 0 < a + b := add_pos_of_pos_of_nonneg (hb.trans_lt hn) hb
  nlinarith only [h, mul_pos hp hs]

/-- All numerical hypotheses are independently checkable rational inequalities.
The last two witnesses are positive-branch bounds, adequate for the three
selected intermediate events. The zero-clipped branch is separate future work. -/
theorem fromLedger (a b x y L U m M t al au bl bu D G X Y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hunit : x ^ 2 + y ^ 2 = 1)
    (hL : L ≤ a ^ 2 + b ^ 2) (hU : a ^ 2 + b ^ 2 ≤ U)
    (hm : m ≤ a ^ 2) (hM : a ^ 2 ≤ M)
    (hdisp : (x-a) ^ 2 + (y-b) ^ 2 ≤ t ^ 2)
    (hLp : 0 < L)
    (_hal : 0 ≤ al) (hau : 0 ≤ au) (_hbl : 0 ≤ bl) (hbu : 0 ≤ bu)
    (hal2 : al ^ 2 ≤ m) (hau2 : M ≤ au ^ 2)
    (hbl2 : bl ^ 2 ≤ L - M) (hbu2 : U - m ≤ bu ^ 2)
    (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hDledger : 2 * D ≤ 1 + L - t ^ 2)
    (hGledger : U - D ^ 2 ≤ G ^ 2)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXcert : X * U ≤ al * D - bu * G)
    (hYcert : Y * U ≤ bl * D - au * G) :
    X ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 - Y ^ 2 := by
  have hAl : al ≤ a := leFromSq al a ha (hal2.trans hm)
  have hAu : a ≤ au := leFromSq a au hau (hM.trans hau2)
  have hBl : bl ≤ b := leFromSq bl b hb (by linarith only [hL,hM,hbl2])
  have hBu : b ≤ bu := leFromSq b bu hbu (by linarith only [hU,hm,hbu2])
  let d := a*x+b*y
  let g := b*x-a*y
  have hd : D ≤ d := by
    change D ≤ a*x+b*y
    nlinarith only [hunit,hL,hdisp,hDledger]
  have hrot : d ^ 2 + g ^ 2 = a ^ 2 + b ^ 2 := by
    calc
      _ = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by dsimp [d,g]; ring
      _ = _ := by rw [hunit,mul_one]
  have hd2 := sqMono D d hD hd
  have hg2 : g ^ 2 ≤ G ^ 2 := by linarith only [hrot,hU,hd2,hGledger]
  have hghi : g ≤ G := leFromSq g G hG hg2
  have hneg : -g ≤ G := leFromSq (-g) G hG (by nlinarith only [hg2])
  have hglo : -G ≤ g := by linarith only [hneg]
  have hAd : al*D ≤ a*d :=
    (mul_le_mul_of_nonneg_right hAl hD).trans (mul_le_mul_of_nonneg_left hd ha)
  have hBd : bl*D ≤ b*d :=
    (mul_le_mul_of_nonneg_right hBl hD).trans (mul_le_mul_of_nonneg_left hd hb)
  have hBg : -(bu*G) ≤ b*g := by
    have h₁ := mul_le_mul_of_nonneg_left hglo hb
    have h₂ := mul_le_mul_of_nonneg_right hBu hG
    nlinarith only [h₁,h₂]
  have hAg : a*g ≤ au*G :=
    (mul_le_mul_of_nonneg_left hghi ha).trans (mul_le_mul_of_nonneg_right hAu hG)
  have hxr : x*(a^2+b^2) = a*d+b*g := by dsimp [d,g]; ring
  have hyr : y*(a^2+b^2) = b*d-a*g := by dsimp [d,g]; ring
  have hr : 0 < a^2+b^2 := hLp.trans_le hL
  have hxmul : X*(a^2+b^2) ≤ x*(a^2+b^2) := by
    calc
      _ ≤ X*U := mul_le_mul_of_nonneg_left hU hX
      _ ≤ al*D-bu*G := hXcert
      _ ≤ a*d+b*g := by linarith only [hAd,hBg]
      _ = _ := hxr.symm
  have hymul : Y*(a^2+b^2) ≤ y*(a^2+b^2) := by
    calc
      _ ≤ Y*U := mul_le_mul_of_nonneg_left hU hY
      _ ≤ bl*D-au*G := hYcert
      _ ≤ b*d-a*g := by linarith only [hBd,hAg]
      _ = _ := hyr.symm
  have hxl : X ≤ x := le_of_mul_le_mul_right hxmul hr
  have hyl : Y ≤ y := le_of_mul_le_mul_right hymul hr
  have hxs := sqMono X x hX hxl
  have hys := sqMono Y y hY hyl
  exact ⟨hxs, by linarith only [hunit,hys]⟩

/-- admitted511/hybrid/freq/three-level-union; conditional on the archived ledger. -/
theorem admitted511_three_level_union (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hunit : x^2 + y^2 = 1)
    (hL : (99992478621615704885 / 100000000000000000000 : ℝ) ≤ a^2+b^2) (hU : a^2+b^2 ≤ (99992478621615704886 / 100000000000000000000 : ℝ))
    (hm : (80492891456736818407 / 100000000000000000000 : ℝ) ≤ a^2) (hM : a^2 ≤ (80492891456736818408 / 100000000000000000000 : ℝ))
    (hdisp : (x-a)^2+(y-b)^2 ≤ (625928092072662719 / 100000000000000000000 : ℝ)^2) :
    (89443038636435765077 / 100000000000000000000 : ℝ)^2 ≤ x^2 ∧ x^2 ≤ 1-(43597544673062742667 / 100000000000000000000 : ℝ)^2 ∧
      (1-(43597544673062742667 / 100000000000000000000 : ℝ)^2-(89443038636435765077 / 100000000000000000000 : ℝ)^2)/2 ≤ 1/200 := by
  have h := fromLedger a b x y (99992478621615704885 / 100000000000000000000 : ℝ) (99992478621615704886 / 100000000000000000000 : ℝ) (80492891456736818407 / 100000000000000000000 : ℝ) (80492891456736818408 / 100000000000000000000 : ℝ) (625928092072662719 / 100000000000000000000 : ℝ) (89717830700890677747 / 100000000000000000000 : ℝ) (89717830700890677748 / 100000000000000000000 : ℝ) (44158336885438616433 / 100000000000000000000 : ℝ) (44158336885438616436 / 100000000000000000000 : ℝ) (99994280380925623823 / 100000000000000000000 : ℝ) (625901959098522101 / 100000000000000000000 : ℝ) (89443038636435765077 / 100000000000000000000 : ℝ) (43597544673062742667 / 100000000000000000000 : ℝ)
    ha hb hx hy hunit hL hU hm hM hdisp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1,h.2,by norm_num⟩

/-- admitted511/hybrid/freq/seeded-minority; conditional on the archived ledger. -/
theorem admitted511_seeded_minority (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hunit : x^2 + y^2 = 1)
    (hL : (99992478621615704885 / 100000000000000000000 : ℝ) ≤ a^2+b^2) (hU : a^2+b^2 ≤ (99992478621615704886 / 100000000000000000000 : ℝ))
    (hm : (18511501810176257231 / 100000000000000000000 : ℝ) ≤ a^2) (hM : a^2 ≤ (18511501810176257232 / 100000000000000000000 : ℝ))
    (hdisp : (x-a)^2+(y-b)^2 ≤ (625928092072662719 / 100000000000000000000 : ℝ)^2) :
    (42460745851710935835 / 100000000000000000000 : ℝ)^2 ≤ x^2 ∧ x^2 ≤ 1-(89999125813049928567 / 100000000000000000000 : ℝ)^2 ∧
      (1-(89999125813049928567 / 100000000000000000000 : ℝ)^2-(42460745851710935835 / 100000000000000000000 : ℝ)^2)/2 ≤ 1/200 := by
  have h := fromLedger a b x y (99992478621615704885 / 100000000000000000000 : ℝ) (99992478621615704886 / 100000000000000000000 : ℝ) (18511501810176257231 / 100000000000000000000 : ℝ) (18511501810176257232 / 100000000000000000000 : ℝ) (625928092072662719 / 100000000000000000000 : ℝ) (43024994840413702519 / 100000000000000000000 : ℝ) (43024994840413702521 / 100000000000000000000 : ℝ) (90266813841765483936 / 100000000000000000000 : ℝ) (90266813841765483938 / 100000000000000000000 : ℝ) (99994280380925623823 / 100000000000000000000 : ℝ) (625901959098522101 / 100000000000000000000 : ℝ) (42460745851710935835 / 100000000000000000000 : ℝ) (89999125813049928567 / 100000000000000000000 : ℝ)
    ha hb hx hy hunit hL hU hm hM hdisp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1,h.2,by norm_num⟩

/-- fresh511/hybrid/freq/seeded-minority; conditional on the archived ledger. -/
theorem fresh511_seeded_minority (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hunit : x^2 + y^2 = 1)
    (hL : (99992723038014886932 / 100000000000000000000 : ℝ) ≤ a^2+b^2) (hU : a^2+b^2 ≤ (99992723038014886933 / 100000000000000000000 : ℝ))
    (hm : (17735846715570614809 / 100000000000000000000 : ℝ) ≤ a^2) (hM : a^2 ≤ (17735846715570614810 / 100000000000000000000 : ℝ))
    (hdisp : (x-a)^2+(y-b)^2 ≤ (629931159561724130 / 100000000000000000000 : ℝ)^2) :
    (41543306932069641360 / 100000000000000000000 : ℝ)^2 ≤ x^2 ∧ x^2 ≤ 1-(90431779663161212629 / 100000000000000000000 : ℝ)^2 ∧
      (1-(90431779663161212629 / 100000000000000000000 : ℝ)^2-(41543306932069641360 / 100000000000000000000 : ℝ)^2)/2 ≤ 1/200 := by
  have h := fromLedger a b x y (99992723038014886932 / 100000000000000000000 : ℝ) (99992723038014886933 / 100000000000000000000 : ℝ) (17735846715570614809 / 100000000000000000000 : ℝ) (17735846715570614810 / 100000000000000000000 : ℝ) (629931159561724130 / 100000000000000000000 : ℝ) (42113948657862295979 / 100000000000000000000 : ℝ) (42113948657862295982 / 100000000000000000000 : ℝ) (90695576696134565194 / 100000000000000000000 : ℝ) (90695576696134565196 / 100000000000000000000 : ℝ) (99994377452678509574 / 100000000000000000000 : ℝ) (629906066607074440 / 100000000000000000000 : ℝ) (41543306932069641360 / 100000000000000000000 : ℝ) (90431779663161212629 / 100000000000000000000 : ℝ)
    ha hb hx hy hunit hL hU hm hM hdisp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1,h.2,by norm_num⟩

end CertNum01.IX28

#print axioms CertNum01.IX28.fromLedger
#print axioms CertNum01.IX28.admitted511_three_level_union
#print axioms CertNum01.IX28.admitted511_seeded_minority
#print axioms CertNum01.IX28.fresh511_seeded_minority
