import IU4102NativeProfileFit
import IU4102NativeRigidPrefix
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


theorem matchingProfile (H : ZF V) (hw : omega w) (shape : CellShape w k p) :
    ∃ h, maps h w w ∧ (lim k → h = p) ∧
      ∀ n v, val h n v → (ColumnZero k p n ↔ void v) := by
  by_cases lk : lim k
  · have gp := shape.2.2 lk
    refine ⟨p,gp,fun _ => rfl,?_⟩
    intro n v nv
    constructor
    · rintro (⟨_,t,nt,zt⟩|⟨step,_⟩)
      · exact unique gp nt nv ▸ zt
      exact (lk.2 step).elim
    exact fun zv => .inl ⟨.inr lk,v,nv,zv⟩
  obtain ⟨h,gh,read⟩ := matchingBase H hw k p
  exact ⟨h,gh,fun h => (lk h).elim,read⟩

theorem Revision.prepareActiveAttachment (H : ZF V) (trees : AddressTrees w a L W)
    (ok : ord k) (ka : sub k a)
    (marks : MarkBank w a L W S) (old : TreeAction w a L W U)
    (rev : Revision w a L W r S U U')
    (kr : sub k r) (mt : rel U' r m t)
    (low : ∀ j n, PhysicalParent w a L W r m j n → j ∈ k) :
    ∃ T T', IncludesMarks S T ∧ (∀ j n, j ∉ k → (row S j n ↔ row T j n)) ∧
      Attachment w a L W T U T' U' r m t := by
  obtain ⟨T,base,inc,same,parents⟩ := marks.prepareActiveParent H trees ok ka low
  have new' : Revision w a L W r T U U' := by
    refine ⟨rev.per,?_,rev.before⟩
    intro j m n mark mn
    by_cases jk : j ∈ k
    · exact (rev.before _ (kr _ jk) _ _).mp mn
    exact rev.keep _ _ _ ((same _ _ jk).mpr mark) mn
  obtain ⟨T',att⟩ := new'.attachSlot H trees base old mt parents
  exact ⟨T,T',inc,same,att⟩

theorem OuterPayload.fillAtFixedLower (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (trial : OuterPayload w a L W k i D)
    (bw : b ∈ w) (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Z)
    (fit : RelativeStripFit k i j b S U D Z) :
    ∃ T R, Grows w a L W S U T R ∧ RelativeStripFit k i j b T R D Z ∧ MarksThrough T R k b := by
  have hw := trees.nats
  have ka := trees.height.1 i ia k (succMem ki)
  have oi := ordMember trees.height ia
  have ne : k ≠ i := by
    intro eq
    subst i
    exact noSelfMem H k (succMem ki)
  have neq : k ≠ j := by
    intro e'
    subst j
    exact (noSelfMem H i) (oi.1 k (succMem ki) i (succMem ij))
  apply fit.fill H hw bw marks per k
  intro T R t bank act ok tw free
  obtain ⟨p,tp⟩ := raw'.cellAt ka tw
  obtain ⟨f,kf,fm⟩ := tp
  obtain ⟨h,gh,hp,read⟩ := matchingProfile H hw (typed (raw'.roster kf) fm).2
  obtain ⟨g,gg,read'⟩ := matchingUp H hw Z i t
  obtain ⟨U',m,rev,mt,_,hit⟩ := trial.change H trees ka ki act bank t b b h g tw free bw bw gh gg
  obtain ⟨Y,mv⟩ := rev.run H trees raw
  obtain ⟨⟨y,ty,req⟩,up⟩ := hit Y mv
  have fix : FixesBelow U' k := fun j m n jk mn => ok.2.2 j m n jk ((rev.before _ jk _ _).mpr mn)
  obtain ⟨T₀,T',inc,same,att⟩ := rev.prepareActiveAttachment H trees (ordMember trees.height ka)
    (trees.height.1 _ ka) bank act (fun _ h => h) mt
    (fun _ _ par => trees.activeParentBelow H zz tr ki ij ka (.inl rfl) par)
  have old := ok.changeParents H (ordMember trees.height ka) ki ij same
  have ni : i ∉ k := fun ik => noSelfMem H k ((ordMember trees.height ka).1 i ik k (succMem ki))
  have upper : MarkedUp Y i t T₀ R b g := by
    intro n v nb nv h
    obtain ⟨m,im,mn⟩ := h
    exact up _ _ nb nv ⟨m,(same i m ni).mpr im,mn⟩
  have get {v q n : V} (mv' : rel D k m v) (tq : rel Z k t q) (nb : n ∈ b) :
      (ColumnZero k v n ↔ ColumnZero k q n) ∧ (lim k → ∀ d, val v n d ↔ val q n d) := by
    have vy := mv.target.cellUnique (mv.cellUnchangedOfLowerFixed H trees fix mt mv') ty
    have qp := raw'.cellUnique tq ⟨f,kf,fm⟩
    subst v q
    obtain ⟨s,ns⟩ := total gh ((omegaOrd H hw).1 _ bw n nb)
    exact ⟨(req.2 n s nb ns).trans (read n s ns).symm,
      fun lk d => (req.1 lk n d nb).symm.trans (by rw [hp lk])⟩
  have grow : Grows w a L W T R T' U' :=
    ⟨att.grows.1,rev.per,inc.chain att.grows.2.2.1,rev.keep⟩
  exact ⟨T',U',grow,⟨⟨old.1.1.extend att (fun _ _ _ _ mv' tq nb => (get mv' tq nb).1),
    old.1.2.1.extend H ki att mv (fun bad => (ne bad.symm).elim)
      (fun _ => upper.matching H hw bw gg read'),
    old.1.2.2.extend H ij att mv (fun bad => (neq bad.symm).elim)
      (fun bad => (ne bad.symm).elim)⟩,
    old.2.1.extend att (fun _ _ _ _ mv' tq nb => (get mv' tq nb).2),fix⟩,att.target⟩

#print axioms OuterPayload.fillAtFixedLower
end IU4102.Native
