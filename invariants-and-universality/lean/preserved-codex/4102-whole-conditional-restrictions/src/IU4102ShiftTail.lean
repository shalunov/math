import IU4102ActiveBank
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


theorem SlotBank.shiftTail (H : ZF V) (trees : AddressTrees w a L W) (hl : ord b)
    (pt : SlotBank w a T) (sound : SoundBelow w a L W b T)
    (perm : SlotPermutation w f) :
    ∃ U, TreeAction w a L W U ∧ BankBelow U T b ∧ ∀ i k l d e, i ∉ b →
      rel U i k l → FreeSlot a L W i k d → FreeSlot a L W i l e → val f d e := by
  obtain ⟨Z,rZ⟩ := graphSpace H w w
  obtain ⟨Y,rY⟩ := sep H Z (SlotPermutation w)
    (permutationF 1 0) (fun _ => w) (by intro; simp only [permutationS,push])
  have spec (g : V) : g ∈ Y ↔ SlotPermutation w g :=
    (rY g).trans (and_iff_right_of_imp fun pf => (rZ g).mpr pf.1)
  have bank {S i : V} (g : maps S i Y) : SlotBank w i S :=
    ⟨retype g fun _ h v' => (spec h).mp (typed g v').2⟩
  obtain ⟨U,gu,steps⟩ := play (b := Y) H trees.height
    (fun i S g => (i ∈ b → val T i g) ∧ (i ∉ b → ShiftStep w a L W f i S g))
    (both (.imp (.mem 2 8) (valF 9 2 0)) (.imp (.imp (.mem 2 8) .bot)
      (shiftStepF 3 4 5 6 7 2 1 0)))
    (push w (push a (push L (push W (push f (push b fun _ => T))))))
    (by intros; simp only [andS,sat,valS,Not,shiftStepS,push]) (by
      intro i ia S gS
      by_cases ib : i ∈ b
      · obtain ⟨h,ih⟩ := total pt.family ia
        exact ⟨h,(spec _).mpr (typed pt.family ih).2,fun g _ =>
          ⟨fun h' => unique pt.family (h'.1 ib) ih,fun eq =>
            ⟨fun _ => eq.symm ▸ ih,fun no => (no ib).elim⟩⟩⟩
      obtain ⟨h,ph,read⟩ := trees.shiftStep H perm (bank gS)
      refine ⟨h,(spec h).mpr ph,fun g gy => ?_⟩
      simpa only [ib, false_implies, true_and, not_false_eq_true, true_implies] using
        read g ((spec g).mp gy))
  have low : BankBelow U T b := by
    intro i ib m n
    obtain ⟨S,pr⟩ := pastExists H U i
    apply relReplace
    intro g
    refine ⟨fun ig => (steps i (typed gu ig).1 S pr g ig).1 ib,?_⟩
    intro tg
    have ia := (typed pt.family tg).1
    obtain ⟨h,ih⟩ := total gu ia
    exact unique pt.family ((steps i ia S pr h ih).1 ib) tg ▸ ih
  have step {i k l S : V} (ib : i ∉ b) (kl : rel U i k l) (pr : past U i S) :
      ∃ m, NextSlot w a L W i S k m ∧ AtMappedDigit w a L W i f m l := by
    obtain ⟨h,uh,kl⟩ := kl
    exact (((steps i (typed gu uh).1 S pr h uh).2 ib k l).mp kl).2
  refine ⟨U,⟨bank gu,?_⟩,low,?_⟩
  · intro i r k l m n kl mn
    by_cases ri : r ∈ i
    · by_cases ib : i ∈ b
      · exact sound _ _ _ _ _ _ ib ((low i ib _ _).mp kl) ((low r (hl.1 _ ib _ ri) _ _).mp mn)
      obtain ⟨S,pr⟩ := pastExists H U i
      obtain ⟨b,next,_,_,_,_,_,sib,_⟩ := step ib kl pr
      have gs := pastMaps gu (trees.height.1 i ((bank gu).types kl).1) pr
      exact (trees.parentMoveLaw H (bank gs) next.2.1
        ((relPastBank pr).mpr ⟨ri,mn⟩)).trans (sib r n)
    exact iff_of_false (fun km => ri (trees.parentType km).1)
      (fun ln => ri (trees.parentType ln).1)
  intro i k l d e ib kl kd le'
  obtain ⟨S,pr⟩ := pastExists H U i
  obtain ⟨b,⟨_,_,c,kc,bc⟩,d',e',bd,de,_,_,le''⟩ := step ib kl pr
  have eq := (trees.digitEq bd bc).trans (trees.digitEq kc kd)
  exact eq ▸ (trees.digitEq le'' le') ▸ de

theorem SlotBank.displaceTail (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (hl : ord l) (pt : SlotBank w a T) (sound : SoundBelow w a L W l T) (dw : d ∈ w) :
    ∃ U, TreeAction w a L W U ∧ BankBelow U T l ∧
      ∀ i m l' j n r s, i ∉ l → rel U i m l' → CellPosition w I z o N j i m n →
        CellPosition w I z o N r i l' s → r ∈ d → j ∉ d := by
  obtain ⟨b,bw,bd⟩ := digitBound H num bank trees dw
  obtain ⟨f,pf,far⟩ := movesPast H trees.nats bw b bw
  obtain ⟨U,act,pre,read⟩ := pt.shiftTail H trees hl sound pf
  refine ⟨U,act,pre,?_⟩
  intro i m l' j n r s il ml pos pos' rk jk
  obtain ⟨d',_,md⟩ := trees.digit (i := i) (act.types ml).2.1
  obtain ⟨e',_,le'⟩ := trees.digit (i := i) (act.types ml).2.2
  exact far d' e' (read i m l' d' e' il ml md le') (bd j i m n d' jk pos md) (bd r i l' s e' rk pos' le')

#print axioms SlotBank.shiftTail
#print axioms SlotBank.displaceTail
end IU4102.Native
