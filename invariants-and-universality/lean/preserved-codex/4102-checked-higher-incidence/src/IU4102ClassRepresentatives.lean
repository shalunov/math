import IU4102IncidentSections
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



/-- Representatives are indexed by all classes on this side,
including classes confined to it. -/
def Representatives (w a L W i p r : V) : Prop :=
  FibreInjection w a L W i r ∧ ∀ b m, val r b m → val p m b

theorem ClassLabels.representatives (H : ZF V) (ad : AD w) (trees : AddressTrees w a L W)
    (classes : ClassLabels w a L W i p priv₀) :
    ∃ r, Representatives w a L W i p r := by
  obtain ⟨q,gq,read⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ h' => h')
  have fi : FibreInjection w a L W i q := ⟨gq,fun k l m km lm =>
    ((read k m).mp km).2.symm.trans ((read l m).mp lm).2,
    fun k l kl => ((read k l).mp kl).2.symm ▸ Siblings.refl⟩
  have sh : SharedLabels w a L W i q False :=
    ⟨gq,fi.2.1,fi.2.2,fun _ kw => fi.abundant H trees ad kw,
      fun _ k kw => ⟨k,(read k k).mpr ⟨kw,rfl⟩⟩,fun h' => h'.elim⟩
  obtain ⟨r,ri,proj⟩ := classes.transversal H trees.nats sh
  exact ⟨r,ri,fun b m bm => proj b m b bm ((read b b).mpr ⟨(typed ri.1 bm).1,rfl⟩)⟩

theorem Representatives.shared (H : ZF V) (rep : Representatives w a L W i p r)
    (sh : SharedLabels w a L W i q local₀) :
    ∃ f, FibreInjection w a L W i f ∧ ∀ t m, val f t m ↔ ∃ b, val q t b ∧ val r b m := by
  obtain ⟨f,gf,read⟩ := chain H sh.labels rep.1.1
  refine ⟨f,⟨gf,?_,?_⟩,read⟩
  · intro t u m tm um
    obtain ⟨b,tb,bm⟩ := (read t m).mp tm
    obtain ⟨c,uc,cm⟩ := (read u m).mp um
    cases rep.1.2.1 b c m bm cm
    exact sh.single t u b tb uc
  intro t m tm
  obtain ⟨b,tb,bm⟩ := (read t m).mp tm
  exact (sh.parent t b tb).trans (rep.1.2.2 b m bm)

def CopiedLink (D i c p r m n : V) : Prop :=
  (Incident c n ∧ ∃ b l, val p m b ∧ val r b l ∧ LinkBit D i l n) ∨
  (¬ Incident c n ∧ LinkBit D i m n)

def copiedLinkF (D i c p r m n : Nat) : F :=
  alt (both (incidentF c n) (ex (ex (both (valF (p+2) (m+2) 1)
    (both (valF (r+2) 1 0) (linkBitF (D+2) (i+2) 0 (n+2)))))))
    (both (.imp (incidentF c n) .bot) (linkBitF D i m n))

theorem copiedLinkS (s : Nat → V) (D i c p r m n : Nat) :
    sat (copiedLinkF D i c p r m n) s ↔ CopiedLink (s D) (s i) (s c) (s p) (s r) (s m) (s n) := by
  simp only [copiedLinkF,CopiedLink,orS,andS,exS,sat,Not,incidentS,valS,linkBitS,push]

def CopiesAt (w a D i c p r Y : V) : Prop :=
  RawAddressData w a Y ∧ (∀ l, l ≠ i → ∀ f, val D l f ↔ val Y l f) ∧
    ∀ m n, m ∈ w → n ∈ w → (LinkBit Y i m n ↔ CopiedLink D i c p r m n)

theorem copyAt (H : ZF V) (raw : RawAddressData w a D) (ki : succ k i) (c p r : V) :
    ∃ Y, CopiesAt w a D i c p r Y := by
  obtain ⟨S,gs,read⟩ := codedGraph (A := el w) (T := fun u => sub u w) H ⟨w,fun _ => Iff.rfl⟩
    (fun m u => ∀ n, n ∈ u ↔ n ∈ w ∧ CopiedLink D i c p r m n)
    (.all (iffF (.mem 0 1) (both (.mem 0 3) (copiedLinkF 4 5 6 7 8 2 0))))
    (push w (push D (push i (push c (push p (fun _ => r)))))) (by intros; simp only [sat,iffS,andS,copiedLinkS,push]) (by
      intro m _
      obtain ⟨u,ok⟩ := sep H w (CopiedLink D i c p r m) (copiedLinkF 1 2 3 4 5 6 0)
        (push D (push i (push c (push p (push r (fun _ => m)))))) (by intro; simp only [copiedLinkS,push])
      exact ⟨u,fun _ h' => ((ok _).mp h').1,fun u' =>
        ⟨fun h' => ext H fun n => (h' n).trans (ok n).symm,fun eq => eq.symm ▸ ok⟩⟩)
  obtain ⟨Y,cy⟩ := changeAtExists H raw.family i S
  have ch := (cy Y).mpr rfl
  have fit : EntryFits w i S := ⟨fun zi => (zi k (succMem ki)).elim,fun _ => gs,
    fun li => (li.2 ⟨k,ki⟩).elim⟩
  have ry := changeAtTyped raw fit ch
  refine ⟨Y,ry,fun l ne => ch.elsewhere raw ne,?_⟩
  intro m n mw nw
  by_cases ia : i ∈ a
  · have ys := (ch.2 i S).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨u,mu⟩ := total gs mw
    have link : LinkBit Y i m n ↔ n ∈ u :=
      ⟨fun ⟨v,mv,nv⟩ => ry.cellUnique mv ⟨S,ys,mu⟩ ▸ nv,fun nu => ⟨u,⟨S,ys,mu⟩,nu⟩⟩
    exact link.trans ((((read m u).mp mu).2 n).trans (and_iff_right nw))
  refine iff_of_false (noBits ry ia m n) ?_
  rintro (⟨_,_,l,_,_,bit⟩|⟨_,bit⟩)
  · exact noBits raw ia l n bit
  exact noBits raw ia m n bit

end IU4102.Native
