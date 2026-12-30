import B2RankWindow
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

theorem rankTree.make (V : ZFCModel.{0}) (π γ κ K J A D : V.obj) :
    ∃ T, rankTree V π γ κ K J A D T := by
  obtain ⟨B,p⟩ := V.cartesian V.omega γ
  obtain ⟨U,g⟩ := V.cartesian (C V) (V.power B)
  obtain ⟨W,h⟩ := V.cartesian (C V) U
  obtain ⟨P,q⟩ := V.cartesian V.omega W
  obtain ⟨T,t⟩ := V.cut P
    (push V.omega (push V.empty (push V.one (push π (push γ (push κ (push K
      (push J (push A (V.env D))))))))))
    (fun s => ∃ n x y w b c, s 0 = V.ordered n b ∧ b = V.ordered x c ∧ c = V.ordered y w ∧
      atLevelOn V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) n x y w)
    (by unfold atLevelOn readLetters matchWindow rankWindow visibleAt takeBits rowStamp Address; sets16410)
  refine ⟨T,fun z => ?_⟩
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
