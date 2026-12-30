import B2CutProbe
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

theorem cutSlot_mask (V : ZFCModel.{0}) (i : Nat) : ∃ m, V.mem m (sharpLiteralMasks V) ∧
    ∀ t, V.mem t m ↔ ∃ a b, (a,i,b) ∈ cutSlots ∧ t = sharpTag V a := by
  by_cases h : i = 5
  · subst i
    refine ⟨_,sharp_mark_mask V,?_⟩
    intro t
    change V.mem t (V.pair (sharpTag V 4) (sharpTag V 4)) ↔ _
    simp [cutSlots,V.laws.pair_spec]
  obtain ⟨f,l⟩ := cutSlot_profile i h
  obtain ⟨m,u,s⟩ := sharp_formula_tag_mask V i f
  refine ⟨m,u,fun t => (s t).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,j,rfl,k⟩
    obtain ⟨b,p⟩ := (l a).mpr ⟨j,k⟩
    exact ⟨a,b,p,rfl⟩
  rintro ⟨a,j,k,rfl⟩
  obtain ⟨b,p⟩ := (l a).mp ⟨j,k⟩
  exact ⟨a,b,rfl,p⟩

structure cutProgram (V : ZFCModel.{0}) (P e k : V.obj) : Prop where
  cells : V.Product V.omega V.omega P
  table : V.Map e V.omega (V.power P)
  heights : V.Map k V.omega V.omega
  grammar : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e
  ranked : sharpParserRanks V (sharpChildrenTags V) e k
  tags : ∀ t i j, sharpTagAt V e t i j ↔ ∃ a b c, (a,b,c) ∈ cutSlots ∧
    t = sharpTag V a ∧ i = sharpTag V b ∧ j = sharpTag V c

theorem cutProgram.make (V : ZFCModel.{0}) : ∃ P e k, cutProgram V P e k := by
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨e,m,t⟩ := sharp_finite_literal_table V p cutSlots
  obtain ⟨k,h,r⟩ := sharp_finite_literal_rank V cutHeights (by
    intro i u v a b
    simp [cutHeights] at a b
    omega)
  refine ⟨P,e,k,p,m,h,⟨?_,?_⟩,?_,t⟩
  · intro a b c d _ x y
    obtain ⟨u,i,j,l,rfl,rfl,rfl⟩ := (t _ _ _).mp x
    obtain ⟨v,n,q,s,e₁,e₂,rfl⟩ := (t _ _ _).mp y
    obtain rfl := sharp_tag_injective V e₁
    obtain rfl := sharp_tag_injective V e₂
    exact congrArg (sharpTag V) (cutSlot_function l s)
  · intro i _
    by_cases yes : ∃ n, i = sharpTag V n
    · obtain ⟨n,rfl⟩ := yes
      obtain ⟨a,b,c⟩ := cutSlot_mask V n
      refine ⟨a,b,fun x _ => Iff.trans ?_ (c x).symm⟩
      constructor
      · rintro ⟨y,v⟩
        obtain ⟨j,l,g,u,rfl,f,rfl⟩ := (t _ _ _).mp v
        obtain rfl := sharp_tag_injective V f
        exact ⟨j,g,u,rfl⟩
      exact fun ⟨a,b,d,f⟩ => ⟨_,(t _ _ _).mpr ⟨a,n,b,d,f,rfl,rfl⟩⟩
    refine ⟨_,sharp_empty_mask V,fun x _ => ⟨?_,fun b => (V.laws.empty_spec _ b).elim⟩⟩
    rintro ⟨y,a⟩
    obtain ⟨_,l,_,_,_,f,_⟩ := (t _ _ _).mp a
    exact (yes ⟨l,f⟩).elim
  intro a i j x y c b l u
  obtain ⟨v,n,q,d,rfl,rfl,rfl⟩ := (t _ _ _).mp b
  have z : 5 ≤ v := Nat.le_of_not_gt (fun b => sharp_atomic_tag_not_child V b c)
  obtain ⟨a,b,w,s,o⟩ := cutSlot_rank d z
  rw [(map_at h l).symm.trans (map_at h (r _ _ w)),(map_at h u).symm.trans (map_at h (r _ _ s))]
  exact sharp_tag_lt V _ _ o


end IU13B2.Dyadic.InternalTree.Loom
