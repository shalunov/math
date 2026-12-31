import MartinLR.Recovery.Outer
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart RR.Internal.Consumer
variable {R : Real M → Real M → Prop} {F : Real M → M.obj} {B : Real M}
variable {H : Real M → Prop}


/-- An instance of (1) with the jump hierarchy as upper oracle w. To
apply this lemma one needs the particular reduction of w at the marked
array. No uniform reduction on presentations is needed. -/
theorem mark_witness {w : Real M} {f : Real M}
    (a : F y = degree f) (u : TLe w (join y m))
    (d : UniformOpen f U) (e : UniformOpen w W)
    (covers : ∀ n, OpenAt U n z)
    (null : ∀ n k, Thin (fun r => OpenAt U n r ∧ ¬OpenAt W n r) k)
    (budget : Budget W) : Witness F y m z := by
  obtain ⟨_,g,h⟩ := d
  obtain ⟨_,l,q⟩ := e
  obtain ⟨i,v⟩ := from_streams g h l q covers null budget
  exact ⟨f,w,i,a,u,v⟩

theorem extend_witness (o : AddressOrder M) {w f : Real M}
    (p : FirstJump.Minima.Internal.RandomMinimum y z)
    (a : F y = degree f) (d : UniformOpen f U) (e : UniformOpen w W)
    (covers : ∀ n, OpenAt U n z)
    (sub : ∀ n r, OpenAt U n r → OpenAt W n r)
    (budget : Budget W)
    (u : ∀ t, MarkAt o.Lex (join y z) t → TLe w (join y (join z t))) :
    ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m) := by
  obtain ⟨t,h⟩ := extend_minimum o p
  refine ⟨join z t,h,?_⟩
  rw [even_join]
  exact mark_witness a (u t (remaining_mark h)) d e covers
    (fun n k => Listing.Lottery.Shift.empty_price (fun r v => v.2 (sub n r v.1)) k) budget

def InnerAt (F : Real M → M.obj) (o : AddressOrder M)
    (b B m t : Real M) :=
  Regular B t ∧ MarkAt (Blocks LexLE o.Lex) (present b B t) m ∧
    ∀ r, F (present b B t) = degree r →
      ∃ i w, NearFull (ProjectedRow b B m (evenPart m) r i) w

/-- The first-row instance needed for the unjoined LR argument. -/
theorem first_projection (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m))) :
    ∃ H, OnCone (fun b => EffectivelyClosed b H ∧
      ∀ B, Coordinates B → ∃ m, Least (Blocks LexLE o.Lex) (Envelope b B H) m ∧
        AE (InnerAt F o b B m)) := by
  obtain ⟨H,a,v⟩ := cofinal_projection ad dc f growth (blocksD lexD o.lexD)
    (obs:=evenPart) (fun r => evenD r) (blocks_anti lex_anti o.antisymm) c
  refine ⟨H,a,fun b d => ⟨(v b d).1,?_⟩⟩
  intro B p
  obtain ⟨u,h⟩ := (v b d).2 B p
  have t := closed_envelope (join_l b B) (scans_of_le (join_r b B)) (v b d).1
  obtain ⟨m,l⟩ := blocks_minimum o t u
  exact ⟨m,l,h m l⟩

theorem first_projection_graph (ad : AD M) (dc : DC M) {A : M.obj} (f : MapsDegrees M A)
    (growth : OnCone (Raises (pull M A))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M A) y m (evenPart m))) :
    ∃ H, OnCone (fun b => EffectivelyClosed b H ∧
      ∀ B, Coordinates B → ∃ m, Least (Blocks LexLE o.Lex) (Envelope b B H) m ∧
        AE (InnerAt (pull M A) o b B m)) :=
  first_projection ad dc (pull_degree f) growth o c

/-- The strip is a first-row restriction. The compact pieces are selected
by a uniform test on the hidden tape alone. Only one successful piece
is needed, with no effective choice of its index. -/
theorem first_recovery {K : N M → Real M → Prop} {V : Real M} {Match : N M → Prop}
    (h : MarkAt (Blocks LexLE R) x (join m t)) (xy : TLe x y)
    (p : EffectivelyClosed x P) (l : P m)
    (d : TLe V x) (b : Budget V) (e : ∀ j r, K j r ↔ ¬OpenAt V j r)
    (scores : ∀ j, K j t → ∃ U W, UniformOpen y U ∧ UniformOpen x W ∧
      FitsScores U W y (join m t) ∧
      (∀ n, ∃ q, Match q ∧ OpenAt U (cp n q) y) ∧
      ∀ r s, P r → K j s → r ≠ m →
        ∃ n, ∀ q, Match q → OpenAt W (cp n q) (join r s)) :
    TLe (IU8114.jump x) y := by
  obtain ⟨g,Q,a,v,c⟩ := h
  obtain ⟨j,u,w⟩ := hidden_piece g d b e
  obtain ⟨U,W,f,k,i,h₁,h₂⟩ := scores j u
  let z := Reader.self x
  apply score_recovery a v g (fun _ _ r => (blocks_iff.mp (c _ r)).1) xy
    (ec_inter (z.even.pull p) (z.odd.pull w)) _ f k i h₁
  · intro r s q
    simp only [id,even_join,odd_join] at q
    exact h₂ _ _ q.1 q.2
  simpa only [id,even_join,odd_join] using (show P m ∧ K j t from ⟨l,u⟩)

end MartinLR.Recovery
