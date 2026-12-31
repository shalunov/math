import Inverse.Assembly
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

/-- Localize the failure of every successful certificate in a uniform
family, at a generic which sees none of the indicated cylinders. -/
theorem avoidWords {F : N M → Prop} (g : OneGeneric B G)
    (d : Check (bit B) F) (u : Computes (bit B) f)
    (h : ∀ i, F i → ¬ InCyl G (f i)) :
    ∃ n, ∀ X, Agree G X n → ∀ i, F i → ¬ InCyl X (f i) := by
  let p := fun i => if F (hi i) then cp 1 (f (hi i)) else 0
  have q : Computes (bit B) p :=
    (d.pre ident.right).choose ((kon 1).pair (u.ap ident.right)) (kon 0)
  obtain ⟨W,w⟩ := represents q.1
  have l (X) : OpenAt W 0 X ↔ ∃ i, F i ∧ InCyl X (f i) := by
    constructor
    · rintro ⟨t,a,v⟩
      obtain ⟨i,r⟩ := (w _ _).mp a
      simp only [p,hi_cp] at r
      split at r
      · rename_i z
        exact ⟨i,z,by rwa [(cp_inj r).2]⟩
      exact (tagged_ne _ r).elim
    rintro ⟨i,a,v⟩
    exact ⟨_,(w _ _).mpr ⟨i,by simp only [p,hi_cp,ite_eq_left a]⟩,v⟩
  rcases g _ _ q w 0 with a|⟨n,b⟩
  · obtain ⟨i,r,v⟩ := (l _).mp a
    exact (h _ r v).elim
  exact ⟨n,fun x e i r v => b x e ((l _).mpr ⟨i,r,v⟩)⟩

theorem generic_strict (g : OneGeneric B G) : ¬ TLe G B := by
  intro p
  let F := fun i => lo i < lo (hi i) ∧ bit G (lo i) ≠ bit (sample (hi i)) (lo i)
  have d : Check (bit B) F := (Check.lt ident.left ident.right.left).both
    (Check.eq (Computes.ap p ident.left) (samplePC ident.right ident.left)).neg
  obtain ⟨n,h⟩ := avoidWords g d ident.right (fun _ h k =>
    h.2 (k.same (sample_mem _) _ h.1))
  let x := Energy.flip n G
  have u : Agree G x n := fun i l => (Energy.flip_near n G i l).symm
  apply h x u (cp n (Cyl x (S n)))
  · simp only [F,lo_cp,hi_cp,Cyl,lo_tab]
    refine ⟨next _,?_⟩
    change bit G n ≠ bit (sample (Cyl x (S n))) n
    rw [←agreeCyl (sample_mem (Cyl x (S n))) n (next _)]
    simp only [x,Energy.flip_bit,ite_true,Energy.other]
    split
    · rename_i e; rw [e]; exact Ne.symm nz
    assumption
  rw [hi_cp]
  exact own _ _

/-- If G is generic even over the oracle computing Z, a computation
of Z from the weaker B and G can be made in B alone. -/
theorem eliminate_generic (g : OneGeneric X G) (p : TLe B X)
    (q : TLe Z X) (r : TLe Z (join B G)) : TLe Z B := by
  have v : Computes (bit (join B G)) (Cyl Z) :=
    Computes.tab (r:=fun _ => bit Z) ident (Computes.ap r ident.right)
  obtain ⟨e,u⟩ := Finite.compile v
  let F := fun k => Ticket B e (lo k) (lo (hi k)) (hi (hi k)) ∧
    outWord (hi (hi k)) ≠ Cyl Z (lengthAt (lo k) (lo (hi k)))
  have d : Check (bit X) F := by
    have n := (ident (o:=bit X)).left.add ident.right.left
    exact Check.both (Computes.trans p (ticketPC B e ident.left ident.right.left ident.right.right))
      (Check.eq ident.right.right.right.right
        (Computes.tab (r:=fun _ => bit Z) n.succ.succ (Computes.ap q ident.right))).neg
  obtain ⟨n,h⟩ := avoidWords g d ident.right.right.left
    (fun _ z a => z.2 ((u _ _).mp (ticket_sound z.1 a)).symm)
  let w := Cyl G n
  obtain ⟨f,l,b⟩ := choose_check (P:=fun i => Ticket B e i w)
    (ticketPC B e ident.left (kon w) ident.right) (fun i => by
      obtain ⟨t,a⟩ := ticket_possible u (own G n) i
      exact ⟨t,a.1⟩)
  apply (l.right.right.look ident).cong
  intro i
  have a := b i
  have k : hi (hi (f i)) = Cyl Z (lengthAt i w) := by
    apply Classical.byContradiction
    intro z
    apply h _ (agreeCyl a.2.1) (cp i (cp w (f i)))
    · simp only [F,lo_cp,hi_cp]
      exact ⟨a,z⟩
    simp only [hi_cp]
    exact sample_mem _
  rw [k,Cyl,lengthAt,look_tab (bitIn Z) (llt (leP _ _) (ltS.mpr (.inr (next _))))]

end Inverse
