import MartinLR.Recovery.Numerator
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

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

variable {a : Real M}

theorem cross_cell (h : Y < p) :
    ∃ X, X < p ∧ Box p u v Y X := by
  let G := fun i => step p *ₙ Y < first p u v i
  have z : 0 < p := llt (zle _) h
  have t : G p := by
    unfold G
    rw [first_end]
    exact prod_strict (step_positive z) h
  have d : InternalSet G := fun i => (Num.const _).lt
    (firstD (Num.const _) (Num.const _) (Num.const _) i)
  obtain ⟨i,w,e⟩ := Machine.least (P:=G) (d (Num.norm (V.root M))) ⟨_,t⟩
  have l := (total i p).resolve_right (fun v => e p v t)
  rcases casesN i with rfl|⟨j,rfl⟩
  · unfold G at w
    rw [first_zero] at w
    exact (lt0 _ w).elim
  have y : first p u v j ≤ step p *ₙ Y :=
    (total _ _).resolve_right (e j (next j))
  exact ⟨j,Sle.mp l,ll y (on_right _ (le_of_lt (next _))),
    ll (le_of_lt w) (coeff_mono _ _ (le_of_lt (next _)) (le_of_lt (next _)))⟩

theorem cell_surj (a b y : Real M) (n : N M) : ∃ x, Cell a b y x n := by
  obtain ⟨X,k,h⟩ := cross_cell (u:=rank a n) (v:=rank b n)
    (rank_bound y n)
  obtain ⟨w,_,z⟩ := number_onto k
  exact ⟨sample w,by unfold Cell;change rank (sample w) n = X at z;rwa [z]⟩

theorem move_onto (a b y : Real M) : ∃ x, Move a b y x := by
  let G := fun n x => ¬Cell a b y x n
  have d : ChoiceDef M G := fun i z =>
    (cellD (RV.const _) (RV.const _) (RV.const _) z i).neg
  have l (n) : Local n (G n) := by
    intro x t q v
    unfold G Cell at *
    rwa [←rank_agree q]
  apply Classical.byContradiction
  intro h
  obtain ⟨n,g⟩ := bounded_stage d l (fun _ _ v _ w e => w (cell_ancestor v e))
    (fun x => Classical.not_forall.mp (show ¬Move a b y x from fun z => h ⟨x,z⟩))
  obtain ⟨x,v⟩ := cell_surj a b y n
  exact g x v

/-- Analogue on the whole array. Hidden coordinates are copied. -/
def Lift (a b : Real M) (w : Real M) :=
  Move a b (evenPart (evenPart w)) (evenPart (oddPart w)) ∧
    oddPart (evenPart w) = oddPart (oddPart w)

theorem lift_join (a b y x : Real M) :
    Lift a b (join y x) ↔ Move a b (evenPart y) (evenPart x) ∧ oddPart y = oddPart x := by
  simp only [Lift,even_join,odd_join]

theorem lift_onto (a b y : Real M) : ∃ x, Lift a b (join y x) := by
  obtain ⟨z,t⟩ := move_onto a b (evenPart y)
  refine ⟨join z (oddPart y),(lift_join ..).mpr ?_⟩
  rw [even_join,odd_join]
  exact ⟨t,rfl⟩

theorem accessible_rank {R : N M → Real M} (v : Accessible (bit x) R)
    (h : Computes (bit x) f) : Computes (bit x) (fun i => rank (R i) (f i)) := by
  apply (rankPC (v.cylinder h) h).cong
  intro i
  exact (rank_agree (agreeCyl (sample_mem (Cyl (R i) (f i))))).symm

theorem reader_move {g h : Real M → Real M} (u : TLe a x) (v : TLe b x)
    (l : Reader x g) (j : Reader x h) :
    EffectivelyClosed x (fun z => Move a b (g z) (h z)) := by
  obtain ⟨L,p,q⟩ := l.window
  obtain ⟨T,k,w⟩ := j.window
  apply compact_checks (G:=fun n z => Cell a b (g z) (h z) n) (p.add k)
  · intro i r s e t
    unfold Cell
    rw [←rank_agree (q _ _ _ (e.mono (leP ..))),←rank_agree (w _ _ _ (e.mono (leQ ..)))]
    exact t
  exact boxPC (shiftPC (kon 1) ident.right)
    ((Computes.trans u (rank_self a)).ap ident.right)
    ((Computes.trans v (rank_self b)).ap ident.right)
    (accessible_rank (l.scans (sampleAccess ident.left)) ident.right)
    (accessible_rank (j.scans (sampleAccess ident.left)) ident.right)

theorem reader_equal {g h : Real M → Real M} (l : Reader x g) (j : Reader x h) :
    EffectivelyClosed x (fun z => g z = h z) := by
  have e : (fun z => g z = h z) = fun z => ∀ n, rank (g z) n = rank (h z) n := by
    funext z
    exact propext ⟨fun p n => by rw [p],
      fun v => Real.by_bit fun i => rank_eq_agree (v (S i)) i (next _)⟩
  rw [e]
  obtain ⟨L,p,q⟩ := l.window
  obtain ⟨T,k,w⟩ := j.window
  apply compact_checks (p.add k)
  · intro i r s t a
    rw [←rank_agree (q _ _ _ (t.mono (leP ..))),←rank_agree (w _ _ _ (t.mono (leQ ..)))]
    exact a
  exact Check.eq (accessible_rank (l.scans (sampleAccess ident.left)) ident.right)
    (accessible_rank (j.scans (sampleAccess ident.left)) ident.right)

theorem lift_closed (u : TLe a x) (v : TLe b x) : EffectivelyClosed x (Lift a b) := by
  let r := Reader.self x
  exact ec_inter (reader_move u v r.even.even r.odd.even)
    (reader_equal r.even.odd r.odd.odd)
end Triangle
end MartinLR.Recovery
