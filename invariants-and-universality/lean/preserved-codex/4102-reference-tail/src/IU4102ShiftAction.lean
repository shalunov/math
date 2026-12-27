import IU4102MoveSlots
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
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}


theorem FibreLift.permutation (H : ZF V) (trees : AddressTrees w a L W)
    (perm : SlotPermutation w f) (lift' : FibreLift w a L W i f g) : SlotPermutation w g := by
  refine ⟨lift'.slots,trees.liftInj H lift' perm.2.1,?_⟩
  intro l lw
  obtain ⟨b,bw,lb⟩ := trees.digit (i := i) lw
  obtain ⟨d,db⟩ := perm.2.2 b bw
  obtain ⟨m,mw,sm,md⟩ := trees.fibreOnto (i := i) H lw (typed perm.1 db).1
  exact ⟨m,(lift'.read m l).mpr ⟨mw,d,b,md,db,lw,sm.symm,lb⟩⟩

def ShiftStep (w a L W f i S h : V) : Prop :=
  ∀ k l, val h k l ↔ k ∈ w ∧ ∃ m, NextSlot w a L W i S k m ∧ AtMappedDigit w a L W i f m l

def shiftStepF (w a L W f i S h : Nat) : F :=
  .all (.all (iffF (valF (h+2) 1 0) (both (.mem 1 (w+2))
    (ex (both (nextSlotF (w+3) (a+3) (L+3) (W+3) (i+3) (S+3) 2 0)
      (atMappedDigitF (w+3) (a+3) (L+3) (W+3) (i+3) (f+3) 0 1))))))

theorem shiftStepS (s : Nat → V) (w a L W f i S h : Nat) :
    sat (shiftStepF w a L W f i S h) s ↔
      ShiftStep (s w) (s a) (s L) (s W) (s f) (s i) (s S) (s h) := by
  simp only [shiftStepF,ShiftStep,sat,iffS,valS,andS,exS,nextSlotS,atMappedDigitS,push]

theorem AddressTrees.shiftStep (H : ZF V) (trees : AddressTrees w a L W)
    (perm : SlotPermutation w f) (prev : SlotBank w i S) :
    ∃ h, SlotPermutation w h ∧ ∀ t, SlotPermutation w t → (ShiftStep w a L W f i S t ↔ t = h) := by
  obtain ⟨p,pp,step⟩ := trees.nextPermutation H prev prev
  have read := ((step p pp).mpr rfl).resolve_left fun bad => noSelfMem H i bad.1
  obtain ⟨g,lg⟩ := trees.lift H i perm.1
  obtain ⟨h,ph,rh⟩ := pp.chainMap H (lg.permutation H trees perm)
  have ok : ShiftStep w a L W f i S h := by
    intro k l
    rw [rh]
    constructor
    · rintro ⟨m,km,ml⟩
      obtain ⟨kw,next⟩ := (read.2 k m).mp km
      exact ⟨kw,m,next,((lg.read m l).mp ml).2⟩
    rintro ⟨kw,m,next,mapped⟩
    exact ⟨m,(read.2 k m).mpr ⟨kw,next⟩,(lg.read m l).mpr ⟨next.1,mapped⟩⟩
  exact ⟨h,ph,fun t pt => ⟨fun other => graphValUnique H pt.1 ph.1 fun k l =>
    (other k l).trans (ok k l).symm,fun eq => eq.symm ▸ ok⟩⟩

theorem AddressTrees.shiftAction (H : ZF V) (trees : AddressTrees w a L W)
    (perm : SlotPermutation w f) :
    ∃ U, TreeAction w a L W U ∧ ∀ i k l d e, rel U i k l → FreeSlot a L W i k d →
      FreeSlot a L W i l e → val f d e := by
  obtain ⟨Z,rZ⟩ := graphSpace H w w
  obtain ⟨Y,rY⟩ := sep H Z (SlotPermutation w)
    (permutationF 1 0) (fun _ => w) (by intro; simp only [permutationS,push])
  have spec (g : V) : g ∈ Y ↔ SlotPermutation w g :=
    (rY g).trans (and_iff_right_of_imp fun pf => (rZ g).mpr pf.1)
  have bank {S i : V} (g : maps S i Y) : SlotBank w i S :=
    ⟨retype g fun _ h v' => (spec h).mp (typed g v').2⟩
  obtain ⟨U,gu,steps⟩ := play (b := Y) H trees.height (ShiftStep w a L W f)
    (shiftStepF 3 4 5 6 7 2 1 0) (push w (push a (push L (push W (fun _ => f)))))
    (by intros; simp only [shiftStepS,push]) (by
      intro i _ S gS
      obtain ⟨h,ph,read⟩ := trees.shiftStep H perm (bank gS)
      exact ⟨h,(spec h).mpr ph,fun g gy => read g ((spec g).mp gy)⟩)
  have step {i k l S : V} (kl : rel U i k l) (pr : past U i S) :
      ∃ m, NextSlot w a L W i S k m ∧ AtMappedDigit w a L W i f m l := by
    obtain ⟨h,uh,kl⟩ := kl
    exact ((steps i (typed gu uh).1 S pr h uh k l).mp kl).2
  refine ⟨U,⟨bank gu,?_⟩,?_⟩
  · intro i r k l m n kl mn
    by_cases ri : r ∈ i
    · obtain ⟨S,pr⟩ := pastExists H U i
      obtain ⟨b,next,_,_,_,_,_,sib,_⟩ := step kl pr
      have gs := pastMaps gu (trees.height.1 i ((bank gu).types kl).1) pr
      exact (trees.parentMoveLaw H (bank gs) next.2.1
        ((relPastBank pr).mpr ⟨ri,mn⟩)).trans (sib r n)
    exact iff_of_false (fun km => ri (trees.parentType km).1)
      (fun ln => ri (trees.parentType ln).1)
  intro i k l d e kl kd le'
  obtain ⟨S,pr⟩ := pastExists H U i
  obtain ⟨b,⟨_,_,c,kc,bc⟩,d',e',bd,de,_,_,le''⟩ := step kl pr
  have eq := (trees.digitEq bd bc).trans (trees.digitEq kc kd)
  exact eq ▸ (trees.digitEq le'' le') ▸ de

end IU4102.Native
