import IU4102BorelTails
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

/-- Both ends may use their own internal banks. There is no
measurability restriction on the observer. -/
def Reindexed (w a L W x y : V) : Prop :=
  ∃ U, DiagramMove w a L W U x y

theorem FixedDiagram.reindexedClass (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (act : Reindexed w a L W x y) : x ∈ X ∧ y ∈ X ∧ meet R a x y := by
  obtain ⟨U,move⟩ := act
  have xx := (data.raw x).mpr move.source
  have yx := (data.raw y).mpr move.target
  obtain ⟨J,xj⟩ := total data.family xx
  obtain ⟨J',yj⟩ := total data.family yx
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B x y J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,xj,yj⟩
  exact ⟨xx,yx,dgm.movedPrefix H data move.per move.acts⟩

theorem FixedDiagram.observedReindexed (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (one : Reindexed w a L W x u) (two' : Reindexed w a L W y v) :
    Observed t f x y ↔ Observed t f u v := by
  have eq := data.equivalence (u := a) (D := X) (fun _ h' => h') (fun _ h' => h')
  have same {x u : V} (a' : Reindexed w a L W x u) (D : V) : val t x D ↔ val t u D := by
    obtain ⟨dx,du,xu⟩ := data.reindexedClass H hw ha lad tw a'
    obtain ⟨S,xs⟩ := total gt dx
    obtain ⟨T,ut⟩ := total gt du
    have st : S = T := by
      apply ext H
      intro b
      exact (rt x S xs b).trans ((and_congr_right fun db =>
        ⟨fun xb => eq.2.2 u x b du dx db (eq.2.1 x u dx du xu) xb,
          fun ub => eq.2.2 x u b dx du db xu ub⟩).trans (rt u T ut b).symm)
    subst T
    exact ⟨fun xd => (unique gt xs xd) ▸ ut,fun ud => (unique gt ut ud) ▸ xs⟩
  exact exists_congr fun b => exists_congr fun d => exists_congr fun _ =>
    and_congr (same one b) (and_congr (same two' d) Iff.rfl)

/-- A concrete, observer-independent local problem on the two chart
maps. This is a predicate, not an existence assertion. -/
def IndexWindows (w a L W p q : V) : Prop :=
  ∀ x y k, maps x w w → maps y w w → k ∈ w →
    ∃ g h, OpenParam w g ∧ OpenParam w h ∧ InsideWord g x k ∧ InsideWord h y k ∧
      ∀ r i j, val g r i → val h r j →
        (∀ b c, val p i b → val p j c → Reindexed w a L W b c) ∧
        (∀ b c, val q i b → val q j c → Reindexed w a L W b c)

theorem FixedDiagram.jointOfIndexWindows (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (win : IndexWindows w a L W p q₀) :
    JointReindexing w R a p q₀ := by
  have eq := data.equivalence (u := a) (D := X) (fun _ h' => h') (fun _ h' => h')
  intro x y k gx gy kw
  obtain ⟨g,h,og,oh,ig,ih,act⟩ := win x y k gx gy kw
  refine ⟨g,h,og,oh,ig,ih,?_⟩
  intro r i j ri rj
  obtain ⟨l,b⟩ := act r i j ri rj
  have back {s t : V} (move : Reindexed w a L W s t) : meet R a t s := by
    obtain ⟨sx,tx,st⟩ := data.reindexedClass H hw ha lad tw move
    exact eq.2.1 s t sx tx st
  exact ⟨⟨fun _ _ u v => (data.reindexedClass H hw ha lad tw (l _ _ u v)).2.2,
    fun _ _ u v => (data.reindexedClass H hw ha lad tw (b _ _ u v)).2.2⟩,
    fun _ _ v u => back (l _ _ u v),fun _ _ v u => back (b _ _ u v)⟩


end IU4102.Native
