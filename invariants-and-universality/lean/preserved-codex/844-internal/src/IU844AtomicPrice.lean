import IU844Transducer
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D H code μ r s t u f g n j x y k i d A V E P coin ε o z L' N W Y m Z X : M}
set_option maxHeartbeats 29000000
set_option maxRecDepth 7600

/-- Uniform subsets at depth L' are arbitrary unions of atoms. The payment
is a finite injection from the prescribed fraction of input words. -/
def WordPayment (W Z L' g V : M) : Prop :=
  ∃ X, Sub X W ∧ Injection Z X ∧
    ∀ s y t, s ∈ᵐ X → App g s y → t ∈ᵐ V → ¬ PrefixEq y t L'

def FinitePrices (w c b P μ d L' : M) : Prop :=
  ∃ N W Y g t Z, N ∈ᵐ w ∧ Sub d N ∧ FuncSpace N b W ∧ FuncSpace L' b Y ∧
    WordMap μ N L' W Y g ∧ t ∈ᵐ c ∧ (∀ s, s ∈ᵐ Z ↔ s ∈ᵐ W ∧ PrefixEq t s d) ∧
    ∀ V, V ∈ᵐ P → UniformAt c V L' → WordPayment W Z L' g V

theorem WordPayment.pays (pay : WordPayment W Z L' g V)
    (a : Reader w c b D H code μ) (fair : Fair w c coin) (dy : Dyadic w d ε)
    (rc : r ∈ᵐ c) (df : Decoder w c D code μ r f) (real : Realizes c N L' g f)
    (dw : d ∈ᵐ w) (nw : N ∈ᵐ w) (dN : Sub d N)
    (fw : FuncSpace N b W) (mg : Maps g W Y) (tc : t ∈ᵐ c)
    (hz : ∀ s, s ∈ᵐ Z ↔ s ∈ᵐ W ∧ PrefixEq t s d) (cl : Clopen w c V) :
    Pays c coin ε f V := by
  obtain ⟨X,xw,inj,av⟩ := pay
  obtain ⟨U,e,cu,app,dy'⟩ := fair.2 d t dw tc
  obtain rfl := dy.unique dy' a.zf a.hw
  have zu := a.zf.byWords a.hw a.cb nw fw dN hz cu
  obtain ⟨B,hB⟩ := a.zf.sep (fun r => ∃ s, s ∈ᵐ X ∧ PrefixEq s r N) c
    (by repeat' first | apply FO.pref | in_step)
  have op : OpenSet w c B := by
    refine ⟨fun r h => ((hB r).1 h).1,?_⟩
    intro r h
    obtain ⟨_,s,sx,sr⟩ := (hB r).1 h
    exact ⟨N,nw,fun t tc rt => (hB t).2 ⟨tc,s,sx,sr.trans rt⟩⟩
  obtain ⟨E,bor,law⟩ := fair.1.1
  obtain ⟨x,bx⟩ := law.2.1.total (bor.2.1 B op)
  have zw : Sub Z W := fun s h => ((hz s).1 h).1
  have sub := fair.atomOrder a.zf a.hw a.cb a.tb nw fw zw xw zu hB inj app bx
  obtain ⟨I,pi⟩ := a.zf.preimage df.1.1 V
  have ie := (a.measurable bor rc df).2 V I (bor.2.1 V cl.1) pi
  obtain ⟨A,ha,ae⟩ := bor.1.2.2.1 I ie
  obtain ⟨v,av'⟩ := law.2.1.total ae
  refine ⟨A,v,fun s => (ha s).trans (and_congr_right fun _ => not_congr (pi s)),av',
    sub.trans (law.mono a.zf a.hw ?_ bx av')⟩
  intro r rb
  obtain ⟨rc',s,sx,sr⟩ := (hB r).1 rb
  refine (ha r).2 ⟨rc',?_⟩
  intro ri
  obtain ⟨l,lv,rl⟩ := (pi r).1 ri
  obtain ⟨y,sy⟩ := mg.1.total (xw s sx)
  exact av s y l sx sy lv (real r s l y rc' sy rl sr)

theorem Reader.finiteDepth (a : Reader w c b D H code μ) (cl : ∀ V, V ∈ᵐ P → Clopen w c V)
    (o : M) (jw : j ∈ᵐ w) :
    ∃ m, m ∈ᵐ w ∧ ∀ k V, k ∈ᵐ j → V ∈ᵐ P → Name w c H code o k V → UniformAt c V m := by
  let R := fun k m => ∀ V, V ∈ᵐ P → Name w c H code o k V → UniformAt c V m
  have dr : Internal₂ R := by
    intro α k m hk hm
    unfold R UniformAt
    repeat' first | apply FO.name | apply FO.pref | in_step
  have tt : ∀ k, k ∈ᵐ j → ∃ m, m ∈ᵐ w ∧ R k m := by
    intro k _
    by_cases h : ∃ V, V ∈ᵐ P ∧ Name w c H code o k V
    · obtain ⟨V,vp,name⟩ := h
      obtain ⟨m,mw,un⟩ := (cl V vp).uniform a.zf a.hw ⟨b,a.tb,a.cb⟩
      exact ⟨m,mw,fun _ _ h => name.unique h a.zf a.inj ▸ un⟩
    · exact ⟨j,jw,fun V vp name => absurd ⟨V,vp,name⟩ h⟩
  obtain ⟨m,mw,lim⟩ := a.zf.finiteBound a.hw jw R dr tt
  refine ⟨m,mw,?_⟩
  intro k V kj vp name x y xc yc eq
  obtain ⟨n,nm,f⟩ := lim k kj
  exact f V vp name x y xc yc (eq.shorten (a.zf.transitiveNat a.hw mw n nm))

theorem Reader.atomicPrice (a : Reader w c b D H code μ)
    (fair : Fair w c coin) (ez : EmptySet z) (so : Succ z o)
    (cl : ∀ V, V ∈ᵐ P → Clopen w c V) (dw : d ∈ᵐ w) (dy : Dyadic w d ε)
    (all : ∀ m, m ∈ᵐ w → FinitePrices w c b P μ d m) : ∃ ρ, Charges w c ε P ρ := by
  refine a.compactPrice fair ez so cl ?_
  intro j jw
  obtain ⟨m,mw,dep⟩ := a.finiteDepth cl o jw
  obtain ⟨N,W,Y,g,t,Z,nw,dN,fw,fy,map,tc,hz,pay⟩ := all m mw
  obtain ⟨r,f,rc,df,real⟩ := a.realize mw fy map
  refine ⟨r,rc,jw,f,df,?_⟩
  intro k V kj vp name
  exact (pay V vp (dep k V kj vp name)).pays a fair dy rc df real dw nw dN fw
    map.1 tc hz (cl V vp)
end IU844
