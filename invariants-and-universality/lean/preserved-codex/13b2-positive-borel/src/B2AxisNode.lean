import B2SplitAlphabet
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
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

def verticalStamp (V : ZFCModel.{0}) (T o n b H : V.obj) :=
  ∃ u v z, u = V.ordered b H ∧ v = V.ordered o u ∧ z = V.ordered n v ∧ V.mem z T

theorem verticalStamp.eq : verticalStamp V T k n b H ↔ V.mem (taggedWord V n k b H) T := by
  refine ⟨?_,fun l => ⟨_,_,_,rfl,rfl,rfl,l⟩⟩
  rintro ⟨_,_,_,rfl,rfl,rfl,l⟩
  exact l

def axisOn (V : ZFCModel.{0}) (ω o π κ γ ξ D₀ D₁ T U n a b w : V.obj) :=
  V.mem n ω ∧ V.sub a n ∧ V.sub b n ∧ V.Map w n ξ ∧
    ∃ f H, V.Map f n κ ∧ V.Map H n γ ∧ symbolTape V D₀ w f ∧ symbolTape V D₁ w H ∧
      ((wellWindow V π a f n ∧ verticalStamp V T o n b H) ∨
       (V.Map f n ω ∧ streamWindow V π a f n ∧ verticalStamp V U o n b H))

abbrev axisLevel (V : ZFCModel.{0}) := axisOn V V.omega V.empty

def axisTree (V : ZFCModel.{0}) (π κ γ ξ D₀ D₁ T U Z : V.obj) :=
  ∀ z, V.mem z Z ↔ ∃ n a b w, z = taggedWord V n a b w ∧ axisLevel V π κ γ ξ D₀ D₁ T U n a b w

theorem axisTree.entry (t : axisTree V π κ γ ξ D₀ D₁ T U Z) :
    V.mem (taggedWord V n a b W) Z ↔ axisLevel V π κ γ ξ D₀ D₁ T U n a b W := by
  refine ⟨fun h => ?_,fun h => (t _).mpr ⟨_,_,_,_,rfl,h⟩⟩
  obtain ⟨_,_,_,_,r,q⟩ := (t _).mp h
  obtain ⟨rfl,u⟩ := ordered_inj (M := V) r
  obtain ⟨rfl,v⟩ := ordered_inj (M := V) u
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact q

theorem axisTree.make (V : ZFCModel.{0}) (π κ γ ξ D₀ D₁ T U : V.obj) :
    ∃ Z, axisTree V π κ γ ξ D₀ D₁ T U Z := by
  obtain ⟨B,p⟩ := V.cartesian V.omega ξ
  obtain ⟨E,g⟩ := V.cartesian (C V) (V.power B)
  obtain ⟨W,h⟩ := V.cartesian (C V) E
  obtain ⟨P,q⟩ := V.cartesian V.omega W
  obtain ⟨Z,t⟩ := V.cut P
    (push V.omega (push V.empty (push π (push κ (push γ (push ξ (push D₀
      (push D₁ (push T (V.env U))))))))))
    (fun s => ∃ n x y w b c, s 0 = V.ordered n b ∧ b = V.ordered x c ∧ c = V.ordered y w ∧
      axisOn V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) n x y w)
    (by unfold axisOn symbolTape verticalStamp wellWindow streamWindow rightAfter Address; sets16410)
  refine ⟨Z,fun z => ?_⟩
  constructor
  · intro l
    obtain ⟨_,n,x,y,w,b,c,eq,e₁,e₂,r⟩ := (t _).mp l
    change z = V.ordered n b at eq
    exact ⟨n,x,y,w,by rw [eq,e₁,e₂]; rfl,r⟩
  rintro ⟨n,x,y,w,rfl,r⟩
  have a := V.omega_ord.1 _ r.1
  have cx : V.mem x (C V) := (V.laws.power_spec _ _).mpr fun _ i => a _ (r.2.1 _ i)
  have cy : V.mem y (C V) := (V.laws.power_spec _ _).mpr fun _ i => a _ (r.2.2.1 _ i)
  have cw : V.mem w (V.power B) := by
    apply (V.laws.power_spec _ _).mpr
    intro j e
    obtain ⟨i,k,rfl⟩ := r.2.2.2.1.1 _ e
    exact (product_entry p _ _).mpr ⟨a _ k,(r.2.2.2.1.2 _ k).1⟩
  exact (t _).mpr ⟨(product_entry q _ _).mpr ⟨r.1,(product_entry h _ _).mpr
    ⟨cx,(product_entry g _ _).mpr ⟨cy,cw⟩⟩⟩,n,x,y,w,_,_,rfl,rfl,rfl,r⟩

end IU13B2.Dyadic.InternalTree.Loom
