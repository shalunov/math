import YuLeast
import LN8111Witnesses

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

def encode (r : Real M) : Plays M := (⟨bit r,bitIn r⟩,⟨bit r,bitIn r⟩)

def diagonal (M : Model.{u}) : Chart.Continuous (cantor M) (plays M) where
  map := encode
  raw := fun z => let g := graphOf (bit (view M z)); M.ordered g g
  defn := fun h => (RV.view h).bit.graph.ord (RV.view h).bit.graph
  correct := by
    intro r
    change M.ordered (graphOf (bit (view M r.v))) (graphOf (bit (view M r.v))) = _
    rw [view_eq]; rfl
  mod := fun _ n => ⟨n,fun _ h => ⟨h,h⟩⟩

def liftPair (M : Model.{u}) : Chart.Continuous (triple M) (square M) where
  map := fun p => (tape p.1.1.val,p.2)
  raw := fun z => M.ordered (tape (val M (firstObj M (firstObj M z)))).v (secondObj M z)
  defn := fun h => (FnV.rd (fstD (fstD h))).tape.v.ord (sndD h)
  correct := by
    rintro ⟨⟨⟨p,h⟩,⟨q,g⟩⟩,r⟩
    simp only [triple,plays,square,fst_pair,snd_pair,h.graph.fun_eq]
  mod := by
    intro x n
    refine ⟨n,fun y h => ⟨?_,h.2⟩⟩
    intro i v
    exact (x.1.1.2.bit_tape i).trans ((congrArg bool (h.1.1 i v)).trans (y.1.1.2.bit_tape i).symm)

def lifted (R : Real M → Real M → Prop) (t : Triple M) := R (tape t.1.1.val) t.2

theorem lifted_at (R : Real M → Real M → Prop) (r s : Real M) :
    lifted R (encode r,s) ↔ R r s := by
  change R (tape (bit r)) s ↔ _
  rw [tape_id]

theorem enumerate (dc : DC M) {R : Real M → Real M → Prop}
    (b : Coded (sq M) (fun p => R p.1 p.2)) (c : ∀ x, AtMostCountable M (R x)) :
    ∃ G H, LN.Enumeration (lifted R) G H :=
  LN.lusin_novikov M dc _ ((liftPair M).preimage (to_borel _ b)) (fun p => c (tape p.1.val))

theorem project (dc : DC M) {R : Real M → Real M → Prop}
    (b : Coded (sq M) (fun p => R p.1 p.2)) (c : ∀ x, AtMostCountable M (R x)) :
    Coded (cant M) (fun x => ∃ y, R x y) := by
  obtain ⟨G,H,u⟩ := enumerate dc b c
  let P := fun (i : N M) z => M.mem ((diagonal M).raw z) (read M H i.v)
  have d : FamilyD P := fun i a => ((diagonal M).defn a).mem ((V.const H).rd i.v)
  have v (i : N M) : Visible (cant M) (P i) := by
    apply coded_congr _ (extract (cant M) dc ((diagonal M).preimage (u.domains.2.2 i).2))
    intro r
    dsimp only [P]; rw [(diagonal M).correct]; rfl
  apply coded_congr _ (someN dc d v)
  intro r
  apply Iff.trans (exists_congr (fun s => (lifted_at R r s).symm))
  apply (u.domain_iff (encode r)).trans
  exact exists_congr fun i => by dsimp only [P]; rw [(diagonal M).correct]; rfl

theorem open_set (dc : DC M) (U : Real M) :
    Coded (cant M) (fun r => OpenAt U 0 r) := by
  have p : Visible (cant M) (fun z => OpenAt U 0 (view M z)) := by
    apply opened dc _ (openD (RV.const _) (Num.const _) (RV.view (V.root M)))
    intro r h
    change OpenAt U 0 (view M r.v) at h
    rw [view_eq] at h
    obtain ⟨v,m,c⟩ := h
    refine ⟨lo v,fun s a => ?_⟩
    change OpenAt U 0 (view M s.v)
    rw [view_eq]; exact ⟨v,m,c.transfer a⟩
  apply coded_congr _ p
  intro r
  change _ ↔ OpenAt U 0 (view M r.v)
  rw [view_eq]

theorem saturation_code (dc : DC M) (U : Real M) :
    Coded (cant M) (SaturatedBody U) := by
  let R := fun x y : Real M => degree x = degree y ∧ ¬OpenAt U 0 y
  apply project dc (R:=R) _ (fun r => countable_class r fun _ p => p.1)
  apply on_square (R:=R)
  exact ((left dc).degree dc (right dc)).both
    (((right dc).asChart dc).pull dc (to_borel _ (open_set dc U))).neg

theorem incidence (dc : DC M) {f : Real M → Real M} (h : RealMap f) {F : M.obj}
    (p : ∀ a r, Member M F a r ↔ degree (f a) = degree r) :
    BorelIncidence M F ∧ Sections M F ∧ ∃ G H, LN.Enumeration (Witnesses M F) G H := by
  have b : BorelIncidence M F :=
    to_borel (sq M) (coded_congr _ (on_square (R:=fun a r => degree (f a) = degree r)
      (((left dc).comp dc h).degree dc (right dc))) (fun t => p _ _))
  have t : Sections M F := fun a => countable_class (f a) (fun r => (p a r).mp)
  obtain ⟨G,H,v,_⟩ := LN.witnesses_lusin_novikov M dc F b t
  exact ⟨b,t,G,H,v⟩

end IU8114.Transport
