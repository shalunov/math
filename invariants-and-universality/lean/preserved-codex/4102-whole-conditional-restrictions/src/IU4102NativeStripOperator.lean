import IU4102LockAction
import IU4102CoordinateProjection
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



def RankWire (w I z o N k U j d : V) : Prop :=
  (∃ l m n, CellPosition w I z o N j k l n ∧ rel U k m l ∧ CellPosition w I z o N d k m n) ∨
  (¬ (∃ l n, CellPosition w I z o N j k l n)) ∧ d = j

def rankWireF (w I z o N k U j d : Nat) : F :=
  alt (ex (ex (ex (both (cellPositionF (w+3) (I+3) (z+3) (o+3) (N+3) (j+3) (k+3) 2 0)
    (both (relF (U+3) (k+3) 1 2) (cellPositionF (w+3) (I+3) (z+3) (o+3) (N+3) (d+3) (k+3) 1 0))))))
    (both (.imp (ex (ex (cellPositionF (w+2) (I+2) (z+2) (o+2) (N+2) (j+2) (k+2) 1 0))) .bot) (.eq d j))

theorem rankWireS (s : Nat → V) (w I z o N k U j d : Nat) :
    sat (rankWireF w I z o N k U j d) s ↔
      RankWire (s w) (s I) (s z) (s o) (s N) (s k) (s U) (s j) (s d) := by
  simp only [rankWireF,RankWire,orS,exS,andS,cellPositionS,relS,sat,Not,push]

theorem CellPosition.coordUnique (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N)
    (p : CellPosition w I z o N j k m n) (q : CellPosition w I z o N d k m n) : j = d := by
  obtain ⟨nw,b,mb,bj⟩ := p
  obtain ⟨_,c,mc,cd⟩ := q
  have bEq : b = c := bank.single mb mc
  subst c
  obtain ⟨t,_,read⟩ := firstNumber H hw num (bank.typeOf mb).2.2 nw
  exact ((read _).mp bj).trans ((read _).mp cd).symm

theorem rankWireGraph (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (per : SlotBank w a U) :
    ∃ g, maps g w w ∧ inj g ∧
      ∀ j d, val g j d ↔ j ∈ w ∧ RankWire w I z o N k U j d := by
  obtain ⟨g,gg,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (RankWire w I z o N k U) (rankWireF 2 3 4 5 6 7 8 1 0)
    (push w (push I (push z (push o (push N (push k (fun _ => U)))))))
    (by intros; simp only [rankWireS,push]) (by
      intro j jw
      by_cases h' : ∃ l n, CellPosition w I z o N j k l n
      · obtain ⟨l,n,jl⟩ := h'
        obtain ⟨m,ml⟩ := per.ontoAt (jl.extent bank).2.1 (jl.extent bank).2.2.1
        obtain ⟨d,dm⟩ := bank.position H hw num (jl.extent bank).2.1 (per.types ml).2.1 jl.1
        refine ⟨d,(dm.extent bank).1,fun t => ⟨?_,fun eq => .inl ⟨l,m,n,jl,ml,eq.symm ▸ dm⟩⟩⟩
        rintro (⟨l',m',n',jl',ml',tm⟩|⟨no,_⟩)
        · obtain ⟨_,rfl,rfl⟩ := jl.fixed num bank jl'
          cases per.distinct ml ml'
          exact (dm.coordUnique H hw num bank tm).symm
        exact (no ⟨l,n,jl⟩).elim
      refine ⟨j,jw,fun t => ⟨?_,fun eq => .inr ⟨h',eq⟩⟩⟩
      rintro (⟨l,_,n,jl,_,_⟩|⟨_,eq⟩)
      · exact (h' ⟨l,n,jl⟩).elim
      exact eq)
  refine ⟨g,gg,?_,read⟩
  intro j t d jd td
  rcases ((read _ _).mp jd).2 with ⟨l,m,n,jl,ml,dm⟩|⟨no,rfl⟩
  · rcases ((read _ _).mp td).2 with ⟨l',m',n',tl,ml',dm'⟩|⟨no,e⟩
    · obtain ⟨_,rfl,rfl⟩ := dm.fixed num bank dm'
      cases per.single ml ml'
      exact jl.coordUnique H hw num bank tl
    exact (no ⟨m,n,e ▸ dm⟩).elim
  rcases ((read _ _).mp td).2 with ⟨l,m,n,tl,ml,jm⟩|⟨_,e⟩
  · exact (no ⟨m,n,jm⟩).elim
  exact e

theorem FitStrip.operatorAtAnyRank (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v)
    (fit : FitStrip w a L W k b h) :
    ∃ f, OpenParam w f ∧ ∀ r t, val f r t ↔ StripColumn w I z o N k b u v h r t := by
  obtain ⟨gh,U,gu,_,send⟩ := fit
  obtain ⟨α,gα,iα,read⟩ := rankWireGraph (k := k) H hw num bank (show SlotBank w a U from ⟨gu⟩)
  obtain ⟨g,og,pull⟩ := coordinateProjection H hw gα iα
  obtain ⟨id',oid,id'v⟩ := stripId H w
  obtain ⟨e,oe,step⟩ := prod.openCoupling H hw prod og oid
  obtain ⟨M,mask⟩ := bank.strip H k b
  obtain ⟨j,mix⟩ := splicer H prod M
  obtain ⟨f,of',after⟩ := oe.after H mix.openMap
  have atPair {r x y t : V} (rx : val u r x) (ry : val v r y) :
      val f r t ↔ CopyStrip w I z o N k b h x y t := by
    obtain ⟨z',xz⟩ := total og.fn (typed prod.fst rx).2
    have gy := (typed prod.snd ry).2
    have gz := (typed og.fn xz).2
    obtain ⟨l,lz,ly⟩ := prod.pair z' y gz gy
    have rl := step r x y z' y l rx ry xz (id'v _ gy) lz ly
    have digit {m n a j d : V} (ha : val h a m)
        (ja : CellPosition w I z o N j k a n) (dm : CellPosition w I z o N d k m n) (v : V) :
        val z' j v ↔ val x d v :=
      ((pull _ _).mp xz).2.2 _ _ ((read _ _).mpr ⟨(ja.extent bank).1,.inl ⟨a,m,n,ja,send _ _ ha,dm⟩⟩) v
    have splice : FixedHead w z' M y t ↔ CopyStrip w I z o N k b h x y t := by
      constructor
      · intro join
        refine ⟨join.1,fun j hj v => join.tail (fun h' => hj ((mask _).mp h')) v,?_⟩
        intro a m n j d v ab am ja dm
        exact (join.head j v ((mask _).mpr ⟨a,n,ab,ja⟩)).symm.trans (digit am ja dm v)
      intro cp
      refine ⟨cp.1,?_⟩
      intro j v
      by_cases jm : j ∈ M
      · obtain ⟨a,n,ab,ja⟩ := (mask _).mp jm
        obtain ⟨m,am⟩ := total gh ab
        obtain ⟨d,dm⟩ := bank.position H hw num (ja.extent bank).2.1 (typed gh am).2 ja.1
        exact ((cp.2.2 a m n j d v ab am ja dm).trans (digit am ja dm v).symm).trans
          ⟨fun zv => .inl ⟨jm,zv⟩,fun zv => (zv.resolve_right fun h' => h'.1 jm).2⟩
      exact (cp.2.1 j (fun h' => jm ((mask _).mpr h')) v).trans
        ⟨fun yv => .inr ⟨jm,yv⟩,fun yv => (yv.resolve_left fun h' => jm h'.1).2⟩
    rw [← splice,← mix.atPair lz ly,after]
    exact ⟨fun ⟨d,rd,dt⟩ => (unique oe.fn rd rl) ▸ dt,fun lt => ⟨l,rl,lt⟩⟩
  refine ⟨f,of',?_⟩
  intro r t
  constructor
  · intro rt
    obtain ⟨x,rx⟩ := total prod.fst (typed of'.fn rt).1
    obtain ⟨y,ry⟩ := total prod.snd (typed of'.fn rt).1
    exact ⟨x,y,rx,ry,(atPair rx ry).mp rt⟩
  rintro ⟨_,_,rx,ry,step'⟩
  exact (atPair rx ry).mpr step'

#print axioms FitStrip.operatorAtAnyRank
end IU4102.Native
