import IU4102PairSplits
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

def ApartRows (f g : V) : Prop := ∀ k l x, val f k x → val g l x → False

theorem payloadCompose (H : ZF V) {T₀ : V → Prop} (gf : maps f w w)
    (gg : graph g (el w) T₀) :
    ∃ h, graph h (el w) T₀ ∧ ∀ k x, val h k x ↔ ∃ m, val f k m ∧ val g m x := by
  obtain ⟨h,gh,read⟩ := codedGraph (A := el w) (T := T₀) H ⟨w,fun _ => Iff.rfl⟩
    (fun k x => ∃ m, val f k m ∧ val g m x)
    (ex (both (valF 3 2 0) (valF 4 0 1))) (push f fun _ => g)
    (by intros; simp only [exS,andS,valS,push])
    (by
      intro k kw
      obtain ⟨m,km⟩ := total gf kw
      obtain ⟨x,mx⟩ := total gg (typed gf km).2
      refine ⟨x,(typed gg mx).2,fun y => ⟨?_,fun e => ⟨m,km,e.symm ▸ mx⟩⟩⟩
      rintro ⟨n,kn,ny⟩
      exact unique gg ((unique gf kn km) ▸ ny) mx)
  exact ⟨h,gh,fun k x => (read k x).trans (and_iff_right_of_imp fun ⟨_,km,_⟩ => (typed gf km).1)⟩

theorem splitRows (H : ZF V) {T₀ : V → Prop} (hw : omega w) (ad : AD w)
    (gf : graph f (el w) T₀) (injf : inj f) :
    ∃ g h, graph g (el w) T₀ ∧ graph h (el w) T₀ ∧ inj g ∧ inj h ∧ ApartRows g h ∧
      (∀ k x, val g k x → ∃ m, val f m x) ∧ (∀ k x, val h k x → ∃ m, val f m x) := by
  obtain ⟨_,σ,rich⟩ := richDigits H hw ad
  obtain ⟨τ,gτ,iτ⟩ := rich.spare
  have map : maps τ w w := retype gτ fun _ _ v => (typed gτ v).2.1
  obtain ⟨g,gg,rg⟩ := payloadCompose H rich.mark gf
  obtain ⟨h,gh,rh⟩ := payloadCompose H map gf
  refine ⟨g,h,gg,gh,?_,?_,?_,?_,?_⟩
  · intro k l x kx lx
    obtain ⟨m,km,mx⟩ := (rg k x).mp kx
    obtain ⟨n,ln,nx⟩ := (rg l x).mp lx
    exact rich.inject k l m km ((injf n m x nx mx) ▸ ln)
  · intro k l x kx lx
    obtain ⟨m,km,mx⟩ := (rh k x).mp kx
    obtain ⟨n,ln,nx⟩ := (rh l x).mp lx
    exact iτ k l m km ((injf n m x nx mx) ▸ ln)
  · intro k l x kx lx
    obtain ⟨m,km,mx⟩ := (rg k x).mp kx
    obtain ⟨n,ln,nx⟩ := (rh l x).mp lx
    exact (typed gτ ln).2.2 ⟨k,(injf m n x mx nx) ▸ km⟩
  · intro k x kx
    obtain ⟨m,_,mx⟩ := (rg k x).mp kx
    exact ⟨m,mx⟩
  · intro k x kx
    obtain ⟨m,_,mx⟩ := (rh k x).mp kx
    exact ⟨m,mx⟩

theorem payloadSupply (H : ZF V) (hw : omega w) (ad : AD w) (ka : k ∈ a) :
    ∃ f g h, TypedRoster w k f ∧ TypedRoster w k g ∧ TypedRoster w k h ∧
      inj f ∧ inj g ∧ inj h ∧ ApartRows f g ∧ ApartRows f h ∧ ApartRows g h := by
  obtain ⟨D,raw,clean⟩ := cleanDataExists H hw a
  obtain ⟨r,dr⟩ := total raw.family ka
  have ir : inj r := by
    by_cases zk : void k
    · exact (clean k r dr).1 zk
    by_cases sk : ∃ j, succ j k
    · intro m n x mx nx
      have tx := (clean k r dr).2.1 sk
      exact ((tx n x nx m).mp ((tx m x mx m).mpr (.inl rfl))).elim id id
    exact (clean k r dr).2.2 ⟨zk,sk⟩
  obtain ⟨f,t,gf,gt,fi,ti,apart,_⟩ := splitRows H hw ad (raw.roster dr) ir
  obtain ⟨g,h,gg,gh,gi,hi,sep',ig,ih⟩ := splitRows H hw ad gt ti
  refine ⟨f,g,h,gf,gg,gh,fi,gi,hi,?_,?_,sep'⟩
  · intro m n x mx nx
    obtain ⟨l,lx⟩ := ig n x nx
    exact apart m l x mx lx
  · intro m n x mx nx
    obtain ⟨l,lx⟩ := ih n x nx
    exact apart m l x mx lx


end IU4102.Native
