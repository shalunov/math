import IU13BNativePayoffPlayCode
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Skipped
variable {V : ZFCModel.{0}} {Γ : Type} {ρ : Γ → Nat → V.obj}

def NativeSignedPayoffMatrix (V : ZFCModel.{0}) (yes : Bool)
    (π WL WR WB HL HB HE R S x e u v a b f p z i q : V.obj) :=
  if yes then
    V.sub u e ∧ V.sub v e ∧ NativePlayWitness V π e u v a b f p z ∧
      NativePlayUniversal V π WL WR WB HL HB HE R S x a b p z i q
  else
    ¬V.sub u e ∨ ¬V.sub v e ∨ Stops V e ∨
      (NativePlayWitness V π e u v a b f p z ∧
        NativePlayUniversal V π WL WR WB HL HB HE S R x a b p z i q)

theorem native_play_witness_scan (π : V.obj) {e u v a b f p z : V.obj → V.obj}
    (re : Register V e) (ru : Register V u) (rv : Register V v)
    (ra : Register V a) (rb : Register V b) (rf : Register V f)
    (rp : Register V p) (rz : Register V z) :
    ScanTest V ρ (fun _ r => NativePlayWitness V π (e r) (u r) (v r) (a r) (b r) (f r) (p r) (z r)) := by
  unfold NativePlayWitness
  apply ScanTest.both (native_total_graph_scan π rf)
  apply ScanTest.both (native_total_graph_scan π rp)
  apply ScanTest.both (native_total_graph_scan π rz)
  apply ScanTest.all
  exact native_bit_stage_scan π re ru rv ra rb rf (Label.top _)

theorem native_play_universal_scan (π WL WR WB HL HB HE : V.obj) {R S x a b p z q : V.obj → V.obj}
    (rR : Register V R) (rS : Register V S) (rx : Register V x) (ra : Register V a)
    (rb : Register V b) (rp : Register V p) (rz : Register V z) (rq : Register V q)
    {i : Γ → V.obj} (li : Label (V := V) ρ i) :
    ScanTest V ρ (fun s r => NativePlayUniversal V π WL WR WB HL HB HE (R r) (S r) (x r)
      (a r) (b r) (p r) (z r) (i s) (q r)) := by
  unfold NativePlayUniversal NativeBitPath
  apply ScanTest.imp (native_total_graph_scan π rq)
  have eq := ScanTest.equal li (Label.fixed V.empty)
  exact (eq.both ((native_bit_path_scan π WL WR WB rx rz).both (native_numeric_hit_scan π HL HB HE rR ra rb rp rq))).either
    (eq.neg.both ((native_bit_path_scan π WL WR WB rx rq).neg.both (native_numeric_hit_scan π HL HB HE rS ra rb rp rq)))

theorem native_signed_matrix_scan (yes : Bool) (π WL WR WB HL HB HE : V.obj)
    {R S x e u v a b f p z q : V.obj → V.obj}
    (rR : Register V R) (rS : Register V S) (rx : Register V x) (re : Register V e)
    (ru : Register V u) (rv : Register V v) (ra : Register V a) (rb : Register V b)
    (rf : Register V f) (rp : Register V p) (rz : Register V z) (rq : Register V q)
    {i : Γ → V.obj} (li : Label (V := V) ρ i) :
    ScanTest V ρ (fun s r => NativeSignedPayoffMatrix V yes π WL WR WB HL HB HE (R r) (S r)
      (x r) (e r) (u r) (v r) (a r) (b r) (f r) (p r) (z r) (i s) (q r)) := by
  have lu := native_payoff_subset (ρ := ρ) ru re
  have lv := native_payoff_subset (ρ := ρ) rv re
  have w := native_play_witness_scan (ρ := ρ) π re ru rv ra rb rf rp rz
  cases yes
  · exact lu.neg.either (lv.neg.either ((native_payoff_stops re).either
      (w.both (native_play_universal_scan π WL WR WB HL HB HE rS rR rx ra rb rp rz rq li))))
  · exact lu.both (lv.both (w.both (native_play_universal_scan π WL WR WB HL HB HE rR rS rx ra rb rp rz rq li)))

end IU13B1.Skipped
