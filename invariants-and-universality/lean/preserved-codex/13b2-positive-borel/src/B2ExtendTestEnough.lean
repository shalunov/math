import B2ExtendTestExternal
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


theorem aboveSlots.room (w : V.mem n V.omega) (k : Nat) :
    ∃ m, V.mem m V.omega ∧ V.mem n m ∧ V.sub n m ∧ aboveSlots V n m (V.env n) k := by
  induction k with
  | zero =>
    exact ⟨_,V.laws.infinity.1.2 _ w,at_top _ _,fun _ e => below_top e,
      V.env n,by intros; omega,by intros; omega,by intros; omega⟩
  | succ k ih =>
    obtain ⟨m,p,l,b,q,a,d,e⟩ := ih
    have z : ¬V.mem m n := fun h => IU16410.not_self V _ (b _ h)
    have t : m ≠ n := fun eq => IU16410.not_self V _ (show V.mem n n by rwa [eq] at l)
    refine ⟨_,V.laws.infinity.1.2 _ p,below_top l,fun _ h => below_top (b _ h),
      push m q,?_,?_,?_⟩
    · rintro (_|i) h
      · exact ⟨at_top _ _,z⟩
      exact ⟨below_top (a i (by omega)).1,(a i (by omega)).2⟩
    · rintro (_|i) h
      · exact fun _ => t
      exact d i (by omega)
    rintro (_|i) (_|j) f h
    · omega
    · intro eq
      change m = q j at eq
      exact IU16410.not_self V _ (show V.mem m m from (show q j = m from eq.symm) ▸ (a j (by omega)).1)
    · omega
    exact e i j (by omega) (by omega)

theorem paddedTest.move {C D : (Nat → V.obj) → Prop} (h : paddedTest V n X Y C D)
    (e : Elementary V X Y j) (w : V.mem n V.omega) (z : V.mem a X) :
    C (V.env a) ↔ D (V.env (V.app j a)) := by
  obtain ⟨k,r⟩ := h
  obtain ⟨m,p,l,b,t⟩ := aboveSlots.room w k
  obtain ⟨U,u⟩ := V.map_space m X
  obtain ⟨W,v⟩ := V.map_space m Y
  obtain ⟨H,g⟩ := pairedRelation.graph (n:=m) (X:=X) (Y:=Y) (U:=U) (W:=W) u v
  obtain ⟨F,G,f,y,q⟩ := r _ _ _ _ ⟨u,v,g⟩ b (V.env n) (fun _ => ⟨l,IU16410.not_self V _⟩) t
  obtain ⟨x,c,d⟩ := Emb.constant m z
  obtain ⟨x',c',d'⟩ := Emb.constant m (e.1.2 _ z).1
  have h₁ : slotValues V (V.env n) x = V.env a := funext fun _ => d _ l
  have h₂ : slotValues V (V.env n) x' = V.env (V.app j a) := funext fun _ => d' _ l
  rw [← h₁,← h₂]
  refine (y _ ((u _).mpr c)).symm.trans (Iff.trans ?_ (q _ ((v _).mpr c')))
  exact e.2.2 _ p _ _ u v _ _ ((g _ _).mp f).2.2 _ _ ((u _).mpr c) ((v _).mpr c')
    (fun _ h => by rw [d _ h,d' _ h])

end IU13B2.Dyadic.InternalTree.Loom
