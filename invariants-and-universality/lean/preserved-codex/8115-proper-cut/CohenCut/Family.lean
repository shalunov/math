import CohenCut.Array
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}
variable {T₀ Q₀ : Real M → Prop} {F : N M → Real M → Prop}
open Consumer

/-- The witnesses are a single internal sequence of names. -/
def Many (A y : Real M) :=
  ∃ H : M.obj, (∀ i, KCut A y (entry M H i)) ∧
    ∀ i j, i ≠ j → degree (entry M H i) ≠ degree (entry M H j) ∧
      degree (join (entry M H i) (entry M H j)) = degree y

theorem proper_name (v : good B i x) : ¬TLe (join B x) (baseAt B x i) :=
  fun d => generic_proper v.1 (((column_le _ _).trans (join_r _ _)).trans d)

theorem cofinal_many (ad : AD M) (A z : Real M) :
    ∃ y, TLe z y ∧ Many A y := by
  let b := join A z
  obtain ⟨x,g⟩ := good_array ad b
  obtain ⟨H,h⟩ := bases_coded b x
  refine ⟨join b x,(join_r A z).trans (join_l _ _),H,fun i => ?_,fun i j q => ?_⟩
  · rw [h]
    exact ⟨(join_l A z).trans (join_l _ _),base_le _ _ _,proper_name (g i),
      baseAt b x i,column x i,rfl,rebuild _ _ _,g i⟩
  rw [h,h]
  have t := together b x q
  exact ⟨fun e => proper_name (g i) (((degree_eq _ _).mp t).2.trans
    (join_le (TLe.refl _) ((degree_eq _ _).mp e).2)),t⟩

theorem cutD (A : Real M) (y : RV C Y) (c : RV C X) :
    D C (fun z => KCut A (Y z) (X z)) := by
  apply (D.TLe (RV.const A) c).and
  apply (D.TLe c y).and
  apply (D.TLe y c).neg.and
  apply D.exR
  apply D.exR
  let b := (RV.view (IU823FO.V.last C)).up
  let g := RV.view (IU823FO.V.last C.up)
  exact ((IU823FO.V.degree b).eq (IU823FO.V.degree c.up.up)).and
    (((IU823FO.V.degree (b.join g)).eq (IU823FO.V.degree y.up.up)).and
    ((genericD b g).and (conullD b g)))

theorem manyD (A : Real M) : Region M (Many A) := by
  intro Γ C X y
  apply D.ex
  let H := IU823FO.V.last C
  apply D.and
  · apply D.allN
    exact cutD _ y.up.up (entryD H.up (Num.norm (IU823FO.V.last _)))
  apply D.allN
  apply D.allN
  let i := (Num.norm (IU823FO.V.last C.up)).up
  let j := Num.norm (IU823FO.V.last C.up.up)
  let x := entryD H.up.up i
  let z := entryD H.up.up j
  apply (i.eq j).neg.imp
  exact ((IU823FO.V.degree x).eq (IU823FO.V.degree z)).neg.and
    ((IU823FO.V.degree (x.join z)).eq (IU823FO.V.degree y.up.up.up))

theorem many_invariant (A x y : Real M) (d : degree x = degree y) :
    Many A x → Many A y := by
  obtain ⟨a,b⟩ := (degree_eq _ _).mp d
  rintro ⟨H,g,h⟩
  refine ⟨H,fun i => ?_,fun i j v => ⟨(h i j v).1,(h i j v).2.trans d⟩⟩
  obtain ⟨p,q,r,B,G,s,t,u⟩ := g i
  exact ⟨p,q.trans a,fun l => r (a.trans l),B,G,s,t.trans d,u⟩

theorem many_cuts (ad : AD M) (A : Real M) : OnCone (Many A) :=
  cone_of_cofinal ad _ (manyD A) (many_invariant A) (cofinal_many ad A)

end CohenCut
