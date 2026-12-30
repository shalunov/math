import B2ArenaWindows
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

theorem windowBack (ι : Inclusion V N₀) {u : N₀.obj}
    (h : sectionEntry N₀ (ι.j T) (ι.j x) (ι.j y) (ι.j n) u) :
    ∃ f, sectionEntry V T x y n f ∧ ι.j f = u := by
  obtain ⟨a,b,_,_,_,p,q,rfl,rfl,rfl,m⟩ := h
  obtain ⟨z,v,e⟩ := (ι.members _ _).mp m
  obtain ⟨j,k,rfl,l,t⟩ := checked_word_pair ι e
  obtain rfl := ι.inj _ _ l
  obtain ⟨c,d,rfl,rfl,r⟩ := checked_word_pair ι t
  obtain ⟨i,f,rfl,rfl,rfl⟩ := checked_word_pair ι r
  exact ⟨f,⟨c,i,_,_,_,(checked_slice ι).mp p,(checked_slice ι).mp q,rfl,rfl,rfl,v⟩,rfl⟩

theorem levelImage (ι : Inclusion V N₀) (T x y : V.obj) (h : V.mem n V.omega) :
    N₀.app (sectionLevels N₀ (ι.j T) (ι.j x) (ι.j y)) (ι.j n) =
      ι.j (V.app (sectionLevels V T x y) n) := by
  apply N₀.laws.ext
  intro z
  rw [(sectionLevels.read _ _ _ _).2 _ ((rank_nat ι).mpr h),ι.members]
  constructor
  · intro e
    obtain ⟨_,c,rfl⟩ := windowBack ι e
    exact ⟨_,((sectionLevels.read _ _ _ _).2 _ h _).mpr c,rfl⟩
  rintro ⟨_,c,rfl⟩
  exact checked_section_entry ι (((sectionLevels.read _ _ _ _).2 _ h _).mp c)

theorem windowWord (ι : Inclusion V N₀) (x : N₀.obj) (h : V.mem n V.omega) :
    ∃ a, real V a ∧ takeBits N₀ x (ι.j n) (ι.j a) ∧ MatchesWord N₀ x (ι.j a) (ι.j n) := by
  obtain ⟨u,t⟩ := observe_prefix N₀ x (ι.j n)
  obtain ⟨a,s,rfl⟩ := old_word ι h t.asSub
  exact ⟨a,(V.laws.power_spec _ _).mpr (fun _ q => V.omega_ord.1 _ h _ (s _ q)),t,
    fun _ m => (t.within m).symm⟩

theorem dropped.image (ι : Inclusion V N₀) (t : dropped V d) {d' : N₀.obj}
    (t' : dropped N₀ d') (h : real V x) :
    N₀.app d' (ι.j x) = ι.j (V.app d x) := by
  have rx := real_image ι h
  have l : N₀.sub (N₀.app d' (ι.j x)) N₀.omega :=
    (N₀.laws.power_spec _ _).mp (t'.1.2 _ rx).1
  have r : N₀.sub (ι.j (V.app d x)) N₀.omega :=
    (N₀.laws.power_spec _ _).mp (real_image ι (t.1.2 _ h).1)
  have same (z) (k : N₀.mem z N₀.omega) :
      N₀.mem z (N₀.app d' (ι.j x)) ↔ N₀.mem z (ι.j (V.app d x)) := by
    rw [t'.2 _ rx _ k]
    rw [← ι.natural] at k
    obtain ⟨i,m,rfl⟩ := (ι.members _ _).mp k
    rw [← ι.succ,ι.mem,ι.mem,t.2 _ h _ m]
  exact N₀.laws.ext _ _ fun _ => ⟨fun m => (same _ (l _ m)).mp m,
    fun m => (same _ (r _ m)).mpr m⟩

end IU13B2.Dyadic.InternalTree.Loom
