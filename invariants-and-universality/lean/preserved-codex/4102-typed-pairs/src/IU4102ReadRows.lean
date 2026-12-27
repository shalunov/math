import IU4102ObservationCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}

theorem RawObservations.follow (H : ZF V) (hw : omega w)
    (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃) (dx : D ∈ X) (raw : RawAddressData w a D)
    (digit : void i ∨ lim i) (gp : maps p w w) (kp : rel D i k p)
    (dw : d ∈ w) :
    ∃ h, history w h ∧ RowTest O h D ∧ ∀ T q, T ∈ X → RawAddressData w a T →
      rel T i k q → RowTest O h T → SameWord p q d := by
  obtain ⟨f,df,kp⟩ := kp
  have ia := (typed raw.family df).1
  have kw := (typed (raw.roster df) kp).1
  obtain ⟨h,gh,read⟩ := obs.prefixCode H hw ia kw gp dw
  refine ⟨h,⟨d,dw,gh⟩,?_,?_⟩
  · intro n j nj
    obtain ⟨m,nm,c⟩ := read n j nj
    exact (obs.coordinate (typed gh nj).2 c dx).mpr
      ((rawTestDigit raw df (raw.roster df) kp digit).mpr nm)
  · rintro T q tx rt ⟨g,tg,kq⟩ test n v nd
    obtain ⟨j,nj⟩ := total gh nd
    obtain ⟨m,nm,c⟩ := read n j nj
    have qm := (rawTestDigit rt tg (rt.roster tg) kq digit).mp
      ((obs.coordinate (typed gh nj).2 c tx).mp (test n j nj))
    have qg : maps q w w := by
      rcases digit with zi|li
      · exact retype ((typed (rt.roster tg) kq).2.1 zi) fun _ _ e =>
          bitsInsideOmega H hw (typed ((typed (rt.roster tg) kq).2.1 zi) e).2
      exact (typed (rt.roster tg) kq).2.2.2 li
    exact ⟨fun nv => (unique gp nm nv) ▸ qm,fun nv => (unique qg qm nv) ▸ nm⟩

theorem RawObservations.edge (H : ZF V) (hw : omega w)
    (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃) (dx : D ∈ X) (raw : RawAddressData w a D)
    (ji : succ j i) (positive : LinkBit D i k n) :
    ∃ h, history w h ∧ RowTest O h D ∧ ∀ T, T ∈ X → RawAddressData w a T →
      RowTest O h T → LinkBit T i k n := by
  obtain ⟨x,⟨f,df,kx⟩,nx⟩ := positive
  obtain ⟨kw,xw⟩ := typed (raw.successor i j f df ji) kx
  obtain ⟨z,zw,_⟩ := hw.1.1
  obtain ⟨o,ow,zo⟩ := hw.1.2 z zw
  obtain ⟨b,bw,c⟩ := obs.plan.onto i k n z (typed raw.family df).1 kw (xw n nx) zw
  obtain ⟨h,gh,read⟩ := constantGraph (A := el o) (B := el w) H ⟨o,fun _ => Iff.rfl⟩ bw
  refine ⟨h,⟨o,ow,gh⟩,?_,?_⟩
  · intro r l rl
    have e := ((read r l).mp rl).2
    subst l
    exact (obs.coordinate bw c dx).mpr ((rawTestBit raw df kx ji).mpr nx)
  intro T tx rt test
  obtain ⟨g,tg⟩ := total rt.family (typed raw.family df).1
  obtain ⟨y,ky⟩ := total (rt.roster tg) kw
  exact ⟨y,⟨g,tg,ky⟩,(rawTestBit rt tg ky ji).mp ((obs.coordinate bw c tx).mp
    (test z b ((read z b).mpr ⟨succMem zo,rfl⟩)))⟩

theorem RawAddressData.digitMap (H : ZF V) (hw : omega w)
    (raw : RawAddressData w a D) (digit : void i ∨ lim i) (kp : rel D i k p) :
    maps p w w := by
  obtain ⟨f,df,kp⟩ := kp
  rcases digit with zi|li
  · have gb := (typed (raw.roster df) kp).2.1 zi
    exact retype gb fun _ _ v' => bitsInsideOmega H hw (typed gb v').2
  exact (typed (raw.roster df) kp).2.2.2 li


end IU4102.Native
