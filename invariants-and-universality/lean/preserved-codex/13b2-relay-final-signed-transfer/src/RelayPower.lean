import RelayEntry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def omegaTower (V : ZFCModel.{0}) : Nat → V.obj
  | 0 => V.omega
  | n+1 => V.power (omegaTower V n)

def towerPool (V : ZFCModel.{0}) (P B : V.obj) (n : Nat) :=
  ∀ {O : IU11121.Forcing.Order V.toSets} (M : Presentation O), V.sub M.carrier P →
    ∀ {G}, ∀ g : Generic O G, ∃ a, V.mem a B ∧ g.name a = omegaTower (extension M g) n

theorem tower_zero (V : ZFCModel.{0}) (P : V.obj) : ∃ B, towerPool V P B 0 := by
  let J : GroundRelation V := fun s Q a => Checked V Q (s 0) a
  have r : InternallyCodedRelation V J := fun ι x y => dChecked V x (ι 0) y
  obtain ⟨B,b⟩ := ground_internal_witness_bound (ground_transitive_cover V) r
    (V.env V.omega) (V.power P)
  refine ⟨B,?_⟩
  intro O M sub G g
  obtain ⟨a,i,j⟩ := b _ ((V.laws.power_spec _ _).mpr sub)
    (IU11121.Extension.labels_total _ _ _)
  exact ⟨_,i,(check_eq M g j).symm.trans (checkInclusion M g).natural⟩

theorem child_sub (s : V.sub a b) :
    V.sub (V.sUnion (V.sUnion a)) (V.sUnion (V.sUnion b)) := by
  intro x i
  obtain ⟨y,m,n⟩ := (V.laws.union_spec _ _).mp i
  obtain ⟨z,d,j⟩ := (V.laws.union_spec _ _).mp m
  exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,s _ d,j⟩,n⟩

theorem thin_product (i : V.Product A B T) (j : V.Product X Y S)
    (a : V.sub A X) (b : V.sub B Y) : V.sub T S := by
  intro x m
  obtain ⟨u,v,d,k,rfl⟩ := (i x).mp m
  exact (product_entry j _ _).mpr ⟨a _ d,b _ k⟩

theorem tower_next (V : ZFCModel.{0}) (P B : V.obj) :
    ∃ R, ∀ {O : IU11121.Forcing.Order V.toSets} (M : Presentation O), V.sub M.carrier P →
      ∀ {G}, ∀ g : Generic O G, ∀ a, V.mem a B →
      ∃ v, V.mem v R ∧ g.name v = (extension M g).power (g.name a) := by
  obtain ⟨T,t⟩ := V.cartesian (V.sUnion (V.sUnion (V.sUnion B))) P
  obtain ⟨X,w⟩ := V.cartesian (V.power T) P
  obtain ⟨Y,y⟩ := V.cartesian (V.sUnion (V.sUnion X)) P
  refine ⟨V.power Y,?_⟩
  intro O M sub G g a m
  let E := extension M g
  obtain ⟨A,r⟩ := V.cartesian (V.sUnion (V.sUnion a)) M.carrier
  have i := thin_product r t (child_sub (fun _ b =>
    (V.laws.union_spec _ _).mpr ⟨_,m,b⟩)) sub
  obtain ⟨N,n⟩ := V.cartesian (V.power A) M.carrier
  have j := thin_product n w (fun _ d => (V.laws.power_spec _ _).mpr
    (fun _ l => i _ (((V.laws.power_spec _ _).mp d) _ l))) sub
  obtain ⟨K,k⟩ := V.cartesian (V.sUnion (V.sUnion N)) M.carrier
  have l := thin_product k y (child_sub j) sub
  let z := E.power (g.name a)
  have s : E.sub z (g.name N) := by
    intro b v
    have u := (E.laws.power_spec _ _).mp v
    obtain ⟨d,d₀,e⟩ := subset_valued M g a A r (.mem 0 1) (fun _ => b)
    have d₁ : g.name d = b := IU11121.Extension.extensional M g _ _ fun x =>
      (e x).trans ⟨And.right,fun h => ⟨u _ h,h⟩⟩
    exact ((ambient_semantics M g n).domain _).mpr ⟨_,d₀,d₁⟩
  obtain ⟨v,b,e⟩ := subset_valued M g N K k (.mem 0 1) (fun _ => z)
  exact ⟨v,(V.laws.power_spec _ _).mpr (fun _ u => l _ (((V.laws.power_spec _ _).mp b) _ u)),
    IU11121.Extension.extensional M g _ _ fun t => (e t).trans ⟨And.right,fun h => ⟨s _ h,h⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
