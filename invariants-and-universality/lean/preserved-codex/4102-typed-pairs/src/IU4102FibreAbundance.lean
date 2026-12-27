import IU4102FibreLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

def InFibre (w a L W i k l : V) : Prop := l ∈ w ∧ Siblings w a L W i k l

structure RichRosters (w a L W i π σ : V) : Prop where
  project : maps π w w
  mark : maps σ w w
  inject : inj σ
  sectionAt : ∀ k l, val σ k l → val π l k
  markParent : ∀ k l, val σ k l → Siblings w a L W i k l
  projectParent : ∀ k l, val π k l → Siblings w a L W i k l
  many : ∀ k, k ∈ w → emb (el w) (fun l => val π l k)
  spare : ∀ k, k ∈ w → emb (el w) (fun l => InFibre w a L W i k l ∧ ¬ ∃ m, val σ m l)
  all : ∀ k, k ∈ w → emb (el w) (InFibre w a L W i k)

variable (trees : AddressTrees w a L W)
include trees

theorem AddressTrees.fibreEmb (H : ZF V) {D₀ T₀ : V → Prop} (kw : k ∈ w)
    (dom : internal D₀) (subw : ∀ d, D₀ d → d ∈ w)
    (ok : ∀ d l, D₀ d → AtDigit w a L W i k d l → T₀ l) :
    emb D₀ T₀ := by
  obtain ⟨f,gf,read⟩ := codedGraph (T := T₀) H dom (AtDigit w a L W i k)
    (atDigitF 2 3 4 5 6 7 1 0) (push w (push a (push L (push W (push i (fun _ => k))))))
    (by intros; simp only [atDigitS,push])
    (fun d dd => by
      obtain ⟨l,_,eq⟩ := trees.atDigit (i := i) H kw (subw d dd)
      exact ⟨l,ok d l dd ((eq l).mpr rfl),eq⟩)
  exact ⟨f,gf,fun d e l dl el' => trees.digitEq ((read d l).mp dl).2.2.2
    ((read e l).mp el').2.2.2⟩

theorem AddressTrees.richRosters (H : ZF V) (ad : AD w) (i : V) :
    ∃ p s, RichRosters w a L W i p s := by
  obtain ⟨π,σ,h⟩ := richDigits H trees.nats ad
  obtain ⟨p,hp⟩ := trees.lift H i h.project
  obtain ⟨s,hs⟩ := trees.lift H i h.mark
  refine ⟨p,s,hp.slots,hs.slots,trees.liftInj H hs h.inject,?_,
    fun _ _ => hs.together,fun _ _ => hp.together,?_,?_,?_⟩
  · intro k l kl
    obtain ⟨kw,d,e,kd,de,lw,sib,le'⟩ := (hs.read k l).mp kl
    exact (trees.liftRead hp lw le' kd kw sib.symm).mpr (h.sectionAt d e de)
  · intro k kw
    obtain ⟨d,dw,kd⟩ := trees.digit (i := i) kw
    apply compose H (h.many d dw)
    apply trees.fibreEmb (i := i) H kw
    · obtain ⟨A,read⟩ := sep H w (fun e => val π e d)
        (valF 1 0 2) (push π fun _ => d) (by intro; simp only [valS,push])
      exact ⟨A,fun e => (read e).trans (and_iff_right_of_imp fun ed => (typed h.project ed).1)⟩
    · exact fun _ ed => (typed h.project ed).1
    · intro e l ed at'
      exact (trees.liftRead hp at'.1 at'.2.2 kd kw at'.2.1.symm).mpr ed
  · intro k kw
    apply compose H h.spare
    apply trees.fibreEmb (i := i) H kw
    · exact sep H w (fun e => ¬ ∃ m, val σ m e)
        (.imp (ex (valF 2 0 1)) .bot) (fun _ => σ) (by intro; simp only [sat,exS,valS,Not,push])
    · exact fun _ h' => h'.1
    · intro e l spare at'
      refine ⟨⟨at'.1,at'.2.1⟩,?_⟩
      rintro ⟨m,ml⟩
      obtain ⟨_,d,e',_,de,_,_,le'⟩ := (hs.read m l).mp ml
      exact spare.2 ⟨d,(trees.digitEq le' at'.2.2) ▸ de⟩
  · intro k kw
    exact trees.fibreEmb (i := i) H kw ⟨w,fun _ => Iff.rfl⟩ (fun _ h' => h')
      (fun _ _ _ at' => ⟨at'.1,at'.2.1⟩)


end IU4102.Native
