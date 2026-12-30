import B2RankSplit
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

theorem forcesGap.fork {p : V.obj} (h : forcesGap M γ T U a b p)
    (k : signedTrees V R γ T U) (g : Generic O S) (q : p ∈ S) :
    ∃ r s, s ∈ S ∧ (bitFork M p a r s ∨ bitFork M p b r s) := by
  obtain ⟨x,u⟩ := possibleBits.make M a p
  obtain ⟨y,v⟩ := possibleBits.make M b p
  obtain ⟨m,l,n,_⟩ := (forcesGap.truth k M g).mpr ⟨p,q,h⟩
  by_contra f
  obtain ⟨i,j⟩ := u.fixed g q m (fun ⟨r,s,w,t⟩ => f ⟨r,s,w,.inl t⟩)
  obtain ⟨c,d⟩ := v.fixed g q l (fun ⟨r,s,w,t⟩ => f ⟨r,s,w,.inr t⟩)
  exact n ⟨x,y,i,c,j,d⟩

theorem forcesGap.down {p r : V.obj} (h : forcesGap M γ T U a b p)
    (e : IU11121.Forcing.Refines O r p) : forcesGap M γ T U a b r :=
  ⟨e.1,IU11121.Forcing.monotone _ _ _ h.2 e⟩

theorem forcingZone.splits [Countable V.obj] (w : forcingZone M γ T U X Z)
    (h : signedTrees V R γ T U) {p : V.obj} (m : V.mem p Z) :
    ∃ a b r s, V.mem a X ∧ V.mem b X ∧ V.mem r Z ∧ V.mem s Z ∧
      forcesGap M γ T U a b r ∧ forcesGap M γ T U a b s ∧
      (bitFork M p a r s ∨ bitFork M p b r s) ∧
      ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s := by
  obtain ⟨a,b,i,j,k⟩ := (w _).mp m
  obtain ⟨_,g,p₀⟩ := generate O k.1
  obtain ⟨r,s,_,l⟩ := k.fork h g p₀
  have e := l.elim (fun z => z.1) (fun z => z.1)
  have d := l.elim (fun z => z.2.1) (fun z => z.2.1)
  exact ⟨a,b,r,s,i,j,w.down m e,w.down m d,k.down e,k.down d,l,l.elim
    (fun z => z.separate) (fun z => z.separate)⟩

theorem dyadic_coverage (h : signedTrees V R γ T U) {G : Set V.obj} (g : Generic (first V) G) :
    exactProjections V (Ext g) R γ T U (ck g γ) (ck g T) (ck g U) := by
  apply (h.exact_iff (checkInclusion (pres V) g)).mpr
  rintro ⟨x,y,a,b,n,_⟩
  obtain ⟨u,rfl⟩ := as_name g x
  obtain ⟨v,rfl⟩ := as_name g y
  obtain ⟨i,p,q⟩ := no_new_real g u (((Ext g).laws.power_spec _ _).mp a)
  obtain ⟨j,s,t⟩ := no_new_real g v (((Ext g).laws.power_spec _ _).mp b)
  exact n ⟨i,j,p,s,q,t⟩

end IU13B2.Dyadic.InternalTree.Loom
