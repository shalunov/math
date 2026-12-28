import IU13BNativePayoffBoth
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode 
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Skipped
variable {V : ZFCModel.{0}}

private theorem payoff_block_pack {π WL WR WB HL HB HE R S : V.obj}
    (yes : Bool) (grid : Grid V π) (rR : real V R) (rS : real V S)
    {X C U W : V.obj → V.obj} (x : Extract V X) (c : Extract V C)
    (u : Extract V U) (w : Extract V W) :
    Two V (fun l r => NativePayoffBlock V yes π WL WR WB HL HB HE R S (X l) (C r) (U r) (W r)) := by
  let H := fun (l r : V.obj) (Z : Fin 5 → V.obj) (i : Fin 1 → V.obj) (B : Fin 1 → V.obj) =>
    NativeSignedPayoffMatrix V yes π WL WR WB HL HB HE R S
      (X l) (C r) (U r) (W r) (Z 0) (Z 1) (Z 2) (Z 3) (Z 4) (i 0) (B 0)
  have q : Two V (Block V H) := by
    apply quantify grid
    intro A B Z J ra rb rz rj Γ env i li
    exact native_signed_matrix_scan yes π WL WR WB HL HB HE
      (Register.fixed rR) (Register.fixed rS) (x.2 A ra)
      (c.2 B rb) (u.2 B rb) (w.2 B rb) (rz 0) (rz 1) (rz 2) (rz 3) (rz 4) (rj 0) (li 0)
  obtain ⟨G,h,e⟩ := q
  refine ⟨G,h,fun l r lr rr => ?_⟩
  refine Iff.trans ?_ (e _ _ lr rr)
  constructor
  · rintro ⟨Z,zr,i,iw,t⟩
    exact ⟨Z,zr,fun _ => i,fun _ => iw,fun B Bm => t _ (Bm 0)⟩
  · rintro ⟨Z,zr,i,iw,t⟩
    exact ⟨Z,zr,i 0,iw 0,fun b hr => t (fun _ => b) (fun _ => hr)⟩

/-- The two signs of the original coded Q are genuinely internal
Σ¹₂ on the existing open-chart coordinate readouts. -/
theorem native_original_payoff_two {π F d k R S Q : V.obj} (grid : Grid V π)
    (num : Numbering V k) (dm : V.Map d F V.omega)
    (di : ∀ s t c, V.mem s F → V.mem t F → V.atPair d s c → V.atPair d t c → s = t)
    (rR : real V R) (rS : real V S) (out : Outcomes V F d k R S Q)
    {X C U W : V.obj → V.obj} (x : Extract V X) (c : Extract V C)
    (u : Extract V U) (w : Extract V W) :
    Two V (fun l r => V.atPair Q (V.ordered (X l) (C r)) (V.ordered (U r) (W r))) ∧
    Two V (fun l r => ¬V.atPair Q (V.ordered (X l) (C r)) (V.ordered (U r) (W r))) := by
  obtain ⟨P,WL,WR,WB,hP,L,Rb,B⟩ := native_payoff_word_bank V F d
  obtain ⟨J,K,HL,HB,HE,hJ,hK,hL,hB,hE⟩ := native_packet_tables V k
  have eq (l r : V.obj) := native_outcomes_block (WL := WL) (WR := WR) (WB := WB)
    (HL := HL) (HB := HB) (HE := HE) grid out (x.1 l) (c.1 r) (u.1 r) (w.1 r)
    (fun _ _ m read => native_bit_path_exact dm m di hP L Rb B read)
    (fun _ _ _ _ _ _ _ ar br => native_numeric_hit num ar br hJ hK hL hB hE)
  obtain ⟨G,g,ge⟩ := payoff_block_pack true grid rR rS (WL := WL) (WR := WR) (WB := WB)
    (HL := HL) (HB := HB) (HE := HE) x c u w
  obtain ⟨H,h,he⟩ := payoff_block_pack false grid rR rS (WL := WL) (WR := WR) (WB := WB)
    (HL := HL) (HB := HB) (HE := HE) x c u w
  exact ⟨⟨G,g,fun l r lr rr => (eq l r).1.trans (ge l r lr rr)⟩,
    ⟨H,h,fun l r lr rr => (eq l r).2.trans (he l r lr rr)⟩⟩

end IU13B1.Skipped
