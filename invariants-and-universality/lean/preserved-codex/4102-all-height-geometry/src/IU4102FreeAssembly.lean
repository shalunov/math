import IU4102FreeMap
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- Record one source and its actual raw run, retaining the graph indices
needed by the code comparison. -/
structure FreeRun (w a L W u v d f S C' E' z g e D₀ U J₀ B t D X I J : V) : Prop where
  names : NamedLetters w d S U z J₀ t X I
  letters : Letters w d S C' X I
  data : FreeDiagram w a L W u f S E' d z g e t X I D₀ D
  eval : val B D J
  root : row C' d t
  range : le v a

theorem FreeRun.agrees (H : ZF V)
    {w a L C E Q W P A G K M X₀ B u v d f S C' E' z g e D₀ U J₀ t D X I J T : V}
    (r : FreeRun w a L W u v d f S C' E' z g e D₀ U J₀ B t D X I J)
    (h : FixedBank w a L C E W P A G K M X₀ B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (free : FreeLadder w a L u v d f S) (anchor : val B D₀ T) :
    ∀ i, i ∈ u → ∀ s, val J i s ↔ val T i s := by
  obtain ⟨dx,ev⟩ := (h.eval D J).mp r.eval
  exact actualRawPrefixLocality H hw ha lad tw h.layout ((h.raw D).mp dx)
    (.inl (subOfLe ha r.range u free.bounds.1)) h.defaults h.codes h.first h.second
    h.tags h.lifts h.reads ev ((h.eval D₀ T).mp anchor).2 (r.data.initial ha free)

structure FreeAssembly
    (w a L C E X₀ B R u v d f W S C' E' Q' z g e D₀ T U J₀ c m : V) : Prop where
  free : FreeLadder w a L u v d f S
  tower' : tower w d S C' E' Q'
  zero : z ∈ w ∧ void z
  reserve : ReservedTag C' E' z g e
  anchor : val B D₀ T
  good : ∀ i F₀, val T i F₀ → DistinctNodes E i F₀
  dom : ∀ p, p ∈ U ↔ RankedCode C' d p
  codes : CodeCrossMap C E C' E' d c
  raw : graph m (row C d) (el X₀)
  early : ∀ x y D D', val m x D → val m y D' → meet R u D D'
  run : ∀ x D, val m x D → ∃ t X I J, val c x t ∧
    FreeRun w a L W u v d f S C' E' z g e D₀ U J₀ B t D X I J

theorem FixedDiagram.freeAssembly (H : ZF V)
    {w a L C E Q W P A G K M X₀ B F' R Y₀ q O u v d z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X₀ B F' R Y₀ q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) (zw : z ∈ w) (zz : void z)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r)
    (uv : u ∈ v) (va : le v a) (td : tail u v d) :
    ∃ f S C' E' Q' g e D₀ T U J₀ c m,
      FreeAssembly w a L C E X₀ B R u v d f W S C' E' Q' z g e D₀ T U J₀ c m := by
  have zd := emptyBelow H zz td.1 (strictTailPositive H uv td)
  obtain ⟨od,f,gf,onto,mon⟩ := td
  obtain ⟨S,free⟩ := actualFreeLadder H hw ha lad tw uv va od (show FreeOrder u v d f from ⟨gf,onto,mon⟩)
    (fun i n r nr => tripleRankIsSucc H hw zz (tr i n r nr)) (allTripleOmegaSlots H hw ha lad zz tr)
  obtain ⟨C',E',Q',tw'⟩ := towerExists H hw od free.ladder'
  obtain ⟨c,cross'⟩ := free.cross H hw ha cnt lad tw tw'
  obtain ⟨D₀,T,base,d₀,good⟩ := h.toFixedBank.goodPoint H hw ha lad tw
  obtain ⟨g,e,res⟩ := actualReservedTags H hw od tw' free.ladder' z (.inl zd)
  obtain ⟨U,dom⟩ := rankedCodeSet H C' d
  obtain ⟨J₀,gj,ij⟩ := historyIndex H hw ad
  obtain ⟨F₀,g₀,run⟩ := h.toFixedBank.makeFreeMap H hw ha lad free tw' zw zz res base dom gj ij
  obtain ⟨m,gm,em⟩ := chain H cross'.graph g₀
  have realized (x D : V) (xd : val m x D) : ∃ t X I J, val c x t ∧
      FreeRun w a L W u v d f S C' E' z g e D₀ U J₀ B t D X I J := by
    obtain ⟨t,xt,td⟩ := (em x D).mp xd
    obtain ⟨X,I,names,sym,diag⟩ := run t D td
    obtain ⟨J,dj⟩ := total h.family (typed gm xd).2
    exact ⟨t,X,I,J,xt,names,sym,diag,dj,(typed cross'.graph xt).2,va⟩
  refine ⟨f,S,C',E',Q',g,e,D₀,T,U,J₀,c,m,free,tw',⟨zw,zz⟩,res,d₀,good,dom,cross',gm,?_,realized⟩
  intro x y D D' xd yd i iu
  obtain ⟨_,_,_,J,_,run₁⟩ := realized x D xd
  obtain ⟨_,_,_,J',_,run₂⟩ := realized y D' yd
  have ia := ha.1 u (subOfLe ha va u uv) i iu
  obtain ⟨r,ir⟩ := total ((h.eval D₀ T).mp d₀).2.1 ia
  have jr := (run₁.agrees H h.toFixedBank hw ha lad tw free d₀ i iu r).mpr ir
  have jr' := (run₂.agrees H h.toFixedBank hw ha lad tw free d₀ i iu r).mpr ir
  have refl : hit E i r r := fun k v kv =>
    ⟨k,v,kv,(towerEquiv H tw lad ha (.inl ia)).1 v (typed (h.toFixedBank.typedAt d₀ ir) kv).2⟩
  exact (h.cutRead ia run₁.eval run₂.eval jr jr').mpr ⟨refl,refl⟩

end IU4102.Native
