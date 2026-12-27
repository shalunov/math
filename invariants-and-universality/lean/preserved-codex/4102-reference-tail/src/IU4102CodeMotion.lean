import IU4102TransportedColumn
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


def CodeMotion (w I z o N L W U x y : V) : Prop :=
  maps y w w ∧ ∀ j d, val y j d ↔ j ∈ w ∧ TransportedDigit w I z o N L W U x j d

def codeMotionF (w I z o N L W U x y : Nat) : F :=
  both (mapsF y w w) (.all (.all (iffF (valF (y+2) 1 0)
    (both (.mem 1 (w+2)) (transportedDigitF (w+2) (I+2) (z+2) (o+2) (N+2) (L+2) (W+2) (U+2) (x+2) 1 0)))))

theorem codeMotionS (s : Nat → V) (w I z o N L W U x y : Nat) :
    sat (codeMotionF w I z o N L W U x y) s ↔
      CodeMotion (s w) (s I) (s z) (s o) (s N) (s L) (s W) (s U) (s x) (s y) := by
  simp only [codeMotionF,CodeMotion,andS,mapsS,sat,iffS,valS,transportedDigitS,push]

theorem codeMotion (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W) (gx : maps x w w) :
    ∃ y, maps y w w ∧ ∀ t, CodeMotion w I z o N L W U x t ↔ t = y := by
  obtain ⟨y,gy,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (TransportedDigit w I z o N L W U x) (transportedDigitF 2 3 4 5 6 7 8 9 10 1 0)
    (push w (push I (push z (push o (push N (push L (push W (push U (fun _ => x))))))))) (by intros; simp only [transportedDigitS,push])
    (fun _ jw => transportedDigit H num bank per trees gx jw)
  have spec : CodeMotion w I z o N L W U x y := ⟨gy,read⟩
  exact ⟨y,gy,fun t => ⟨fun other => graphValUnique H other.1 gy fun j d =>
    (other.2 j d).trans (read j d).symm,fun eq => eq.symm ▸ spec⟩⟩

theorem CodeMotion.idle (mv : CodeMotion w I z o N L W U x y)
    (jw : j ∈ w) (no : ¬ Occupied w I z o N j) (v : V) : val y j v ↔ val x j v := by
  refine (mv.2 j v).trans ⟨?_,fun jv => ⟨jw,.inr ⟨no,jv⟩⟩⟩
  rintro ⟨_,⟨i,l,n,_,pos,_⟩|⟨_,jv⟩⟩
  · exact (no ⟨i,l,n,pos⟩).elim
  exact jv

theorem CodeMotion.readColumn (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W) (gx : maps x w w)
    (mv : CodeMotion w I z o N L W U x y) (ld : rel N i l d)
    (col : TransportedColumn w I z o N L W U x i l q) :
    TrialStream w I z o y d q := by
  obtain ⟨ia,lw,_⟩ := bank.typeOf ld
  have gq : maps q w w := by
    obtain ⟨_,_,_,_,_,_,motion⟩ := id col
    exact motion.1
  refine ⟨gq,?_⟩
  intro n t
  by_cases nw : n ∈ w
  · obtain ⟨j,pos⟩ := bank.position H trees.nats num ia lw nw
    rw [pos.digit H trees.nats num bank ld y t,mv.2 j t]
    refine ⟨fun nt => ⟨nw,(pos.extent bank).1,.inl ⟨i,l,n,q,pos,col,nt⟩⟩,?_⟩
    rintro ⟨_,_,⟨i',l',n',q',pos',col',nt⟩|⟨no,_⟩⟩
    · obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
      obtain ⟨_,_,eq⟩ := transportedColumn H num bank per trees gx ia lw
      exact (((eq q').mp col').trans ((eq q).mp col).symm) ▸ nt
    exact (no ⟨i,l,n,pos⟩).elim
  exact iff_of_false (fun nt => nw (typed gq nt).1) (fun t' => nw t'.1)

theorem CodeMotion.reverse (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (inv : TreeAction w a L W U') (rev : ∀ i l k, rel U' i l k ↔ rel U i k l)
    (gx : maps x w w) (mv : CodeMotion w I z o N L W U x y) : CodeMotion w I z o N L W U' y x := by
  refine ⟨gx,?_⟩
  intro j t
  have fwd (t : V) (jt : val x j t) : TransportedDigit w I z o N L W U' y j t := by
    have jw := (typed gx jt).1
    by_cases occ : Occupied w I z o N j
    · obtain ⟨i,m,n,pos⟩ := occ
      obtain ⟨_,ia,mw,nw⟩ := pos.extent bank
      obtain ⟨b,mb⟩ := bank.slot ia mw
      obtain ⟨l,ml⟩ := per.defined ia mw
      obtain ⟨d,ld⟩ := bank.slot ia (per.types ml).2.2
      obtain ⟨p,gp,ep⟩ := trialStream H trees.nats num gx (bank.typeOf mb).2.2
      obtain ⟨q,_,eq⟩ := per.streamMotion H trees ia gp
      have step := (eq q).mpr rfl
      have sp := (ep p).mpr rfl
      have sq := mv.readColumn H num bank per trees gx ld ⟨m,b,p,ml,mb,sp,step⟩
      exact .inl ⟨i,m,n,p,pos,⟨l,d,q,(rev _ _ _).mpr ml,ld,sq,
        step.reverse H per trees inv rev ia gp⟩,
        (sp.2 n t).mpr ⟨nw,(pos.digit H trees.nats num bank mb x t).mpr jt⟩⟩
    exact .inr ⟨occ,(mv.idle jw occ t).mpr jt⟩
  refine ⟨fun jt => ⟨(typed gx jt).1,fwd t jt⟩,?_⟩
  rintro ⟨jw,jt⟩
  obtain ⟨d,jd⟩ := total gx jw
  obtain ⟨_,_,read⟩ := transportedDigit H num bank inv trees mv.1 jw
  have supply {u : V} (ju : val x j u) : TransportedDigit w I z o N L W U' y j u := by
    exact fwd u ju
  exact (((read d).mp (supply jd)).trans ((read t).mp jt).symm) ▸ jd


end IU4102.Native
