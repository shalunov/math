import IU4102ThreeCharts
import IU4102JointMoves
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q W P A G K M X B F' R Y q O k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃
  q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ U₀ U₁ Y₀ Y₁ : V}

/-- The two actions have the same preimage at each slot below the split.
Transport both slot comparisons to the simple prefix of the middle diagram. -/
theorem TripleSeed.commonActions (H : ZF V)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ka : k ∈ a)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (fl : DiagramMove w a L W U₀ D₀ Y₀) (fm : DiagramMove w a L W U₁ D₁ Y₁)
    (pre : RawBelow Y₀ Y₁ k) : BankBelow U₀ U₁ k := by
  obtain ⟨J₂,d₂,simple⟩ := seed.initial
  obtain ⟨J₀,d₀⟩ := total data.family seed.in₀
  obtain ⟨J₁,d₁⟩ := total data.family seed.in₁
  obtain ⟨T₀,t₀⟩ := total data.family ((data.raw Y₀).mpr fl.target)
  obtain ⟨T₁,t₁⟩ := total data.family ((data.raw Y₁).mpr fm.target)
  have read {D D' J J' : V} (d : val B D J) (d' : val B D' J') :
      ReadDiagrams w a L W P A G K M C E Q X B D D' J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,d,d'⟩
  have left := (read d₀ d₂).commonRead H ka seed.left.1
  have right := (read d₁ d₂).commonRead H ka seed.right.1
  have same := (read t₀ t₁).commonRead H ka pre
  intro r rk m n
  have agree {u v : V} (l : rel U₀ r u n) (b : rel U₁ r v n) : u = v := by
    obtain ⟨f,g,x,y,tf,dg,nx,uy,e⟩ :=
      (read d₀ t₀).symm H ((read d₀ t₀).allAligned H fl.per fl.acts l)
    obtain ⟨h,p,z,s,th,dp,nz,vs,e'⟩ :=
      (read d₁ t₁).symm H ((read d₁ t₁).allAligned H fm.per fm.acts b)
    exact (read t₀ d₂).nodeUnique H simple rk
      ⟨f,g,x,y,tf,(left r rk g).mp dg,nx,uy,e⟩
      ⟨h,p,z,s,(same r rk h).mpr th,(right r rk p).mp dp,nz,vs,e'⟩
  constructor
  · intro l
    obtain ⟨ra,_,nw⟩ := fl.per.types l
    obtain ⟨v,b⟩ := fm.per.ontoAt ra nw
    exact (agree l b).symm ▸ b
  intro b
  obtain ⟨ra,_,nw⟩ := fm.per.types b
  obtain ⟨u,l⟩ := fl.per.ontoAt ra nw
  exact agree l b ▸ l

#print axioms TripleSeed.commonActions

end IU4102.Native
