import Directed.ObservationCut
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {E R₀ S₀ : Real M → Prop}

def Separating (F : Real M → Real M) (R₀ S₀ : Real M → Prop) (n : N M)
    (P : N M → Prop) (x : Real M) :=
  (R₀ x → P (Cyl (F x) n)) ∧ (S₀ x → ¬P (Cyl (F x) n))

theorem separation_approx (ad : AD M) (g : MapD F) (d : Region M R₀) (t : Region M S₀)
    (u : divided F R₀ S₀) (b : N M) :
    ∃ n P, LocalPred M P ∧ Thin (fun x => ¬Separating F R₀ S₀ n P x) b := by
  let L := fun i x => bit (F x) (lo (hi i)) = hi (hi i)
  have h : ChoiceDef M L := fun i x => (bitD (g x) i.hi.lo).eq i.hi.hi
  let H := fun (i : N M) x => (i = 0 → ¬R₀ x) ∧ (i = 1 → ¬S₀ x)
  have k : ChoiceDef M H := fun i x =>
    ((i.eq (Num.const 0)).imp (d x).neg).and ((i.eq (Num.const 1)).imp (t x).neg)
  obtain ⟨U,C,v,a⟩ := open_rows ad h (S b)
  obtain ⟨V,R,w,r⟩ := open_rows ad k (S b)
  have c (x) (p : ¬OpenAt U 0 x) (i j z) :
      bit (F x) j = z ↔ OpenAt C (cp i (cp j z)) x := by
    simpa only [L,hi_cp,lo_cp] using a x p (cp i (cp j z))
  have l (x) (p : ¬OpenAt V 0 x) :
      (¬R₀ x ↔ OpenAt R 0 x) ∧ (¬S₀ x ↔ OpenAt R 1 x) := by
    rw [←r x p 0,←r x p 1]
    exact ⟨⟨fun e => ⟨fun _ => e,fun z => (nz z.symm).elim⟩,fun y => y.1 rfl⟩,
      ⟨fun e => ⟨fun z => (nz z).elim,fun _ => e⟩,fun y => y.2 rfl⟩⟩
  obtain ⟨n,e⟩ := disjoint_level u c l
  let P := fun i => ∃ x, ¬OpenAt U 0 x ∧ ¬OpenAt V 0 x ∧ R₀ x ∧ i = Cyl (F x) n
  have q : LocalPred M P := by
    intro Γ A _ i
    apply IU823FO.D.exR
    let x := RV.view (IU823FO.V.last A)
    exact (openR U 0 x).neg.and ((openR V 0 x).neg.and
      ((d x).and (i.up.eq (cylD (g x) (Num.const _)))))
  refine ⟨n,P,q,(v.either w).sub ?_⟩
  intro y m
  apply or_iff_not_imp_left.mpr
  intro y₀
  apply Classical.byContradiction
  intro y₁
  apply m
  refine ⟨fun p => ⟨y,y₀,y₁,p,rfl⟩,?_⟩
  rintro p ⟨x,x₀,x₁,z,s⟩
  exact e x y x₀ y₀ x₁ y₁ z p (agreeCyl (by rw [←s];exact own _ _))

def Observable (F : Real M → Real M) (D E : Real M → Prop) :=
  ∀ x y, D x → D y → F x = F y → E x → E y

theorem observable_approx (ad : AD M) (g : MapD F) (d : Region M D) (t : Region M E)
    (o : Observable F D E) (b : N M) :
    ∃ n P, LocalPred M P ∧ Thin (fun x => D x ∧ ¬ (E x ↔ P (Cyl (F x) n))) b := by
  have r : Region M (fun x => D x ∧ E x) := fun x => (d x).and (t x)
  have s : Region M (fun x => D x ∧ ¬E x) := fun x => (d x).and (t x).neg
  obtain ⟨n,P,p,e⟩ := separation_approx (R₀:=fun x => D x ∧ E x)
    (S₀:=fun x => D x ∧ ¬E x) ad g r s
    (fun _ _ z v u => v.2 (o _ _ z.1 v.1 u z.2)) b
  refine ⟨n,P,p,e.sub ?_⟩
  rintro x ⟨w,u⟩ ⟨a,c⟩
  exact u ⟨fun h => a ⟨w,h⟩,fun h => not_not.mp fun j => c ⟨w,j⟩ h⟩

end Predictor

end Directed
