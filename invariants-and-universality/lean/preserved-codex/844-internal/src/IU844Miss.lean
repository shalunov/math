import IU844Causality
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c P b D T I A r p t U V F n : M} {G : M → M → M → Prop}
set_option maxHeartbeats 18500000
set_option maxRecDepth 5400

def MissLevels (w c D T P F : M) : Prop :=
  Graph F w ∧ ∀ n U, App F n U → ∀ d, d ∈ᵐ U ↔
    ∃ r t p V, r ∈ᵐ c ∧ t ∈ᵐ c ∧ Ordered r t d ∧ App P r p ∧ Round D T p n V ∧ ¬ t ∈ᵐ V

theorem ZF.missLevels (zf : ZF M) (w c D T P : M) : ∃ F, MissLevels w c D T P F := by
  obtain ⟨Q,hQ⟩ := zf.product c c
  let R := fun n d => ∃ r t p V, r ∈ᵐ c ∧ t ∈ᵐ c ∧ Ordered r t d ∧
      App P r p ∧ Round D T p n V ∧ ¬ t ∈ᵐ V
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R
    repeat' first | apply FO.round | in_step
  obtain ⟨F,hF,rep⟩ := zf.boundedGraph R w Q dR
  refine ⟨F,hF,?_⟩
  intro n U fu d
  rw [(rep n (hF.domain fu) U).1 fu d]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨r,t,_,_,hr,ht,o,_⟩ := h
  exact (hQ d).2 ⟨r,t,hr,ht,o⟩

theorem MissLevels.at_pair (levels : MissLevels w c D T P F)
    (zf : ZF M) (fu : App F n U) :
    App U r t ↔ r ∈ᵐ c ∧ t ∈ᵐ c ∧
      ∃ p V, App P r p ∧ Round D T p n V ∧ ¬ t ∈ᵐ V := by
  constructor
  · rintro ⟨d,hd,od⟩
    obtain ⟨x,y,p,V,hx,hy,o,h⟩ := (levels.2 n U fu d).1 hd
    obtain ⟨rfl,rfl⟩ := od.inj o
    exact ⟨hx,hy,p,V,h⟩
  · rintro ⟨hr,ht,p,V,h⟩
    obtain ⟨d,o⟩ := zf.ordered r t
    exact ⟨d,(levels.2 n U fu d).2 ⟨r,t,p,V,hr,ht,o,h⟩,o⟩

theorem MissLevels.sampler (levels : MissLevels w c D T P F) (zf : ZF M)
    (sample : Samples w c b D T I G P) : MissSampler w c D T I F := by
  intro r hr
  obtain ⟨p,hp⟩ := sample.1.total hr
  have play := sample.2 r p hp
  refine ⟨p,play.1,play.2.1,?_⟩
  intro n V t hn hv ht miss
  obtain ⟨U,fu⟩ := levels.1.total hn
  exact ⟨U,fu,(levels.at_pair zf fu).2 ⟨hr,ht,p,V,hp,hv,miss⟩⟩

theorem MissLevels.open_square (levels : MissLevels w c D T P F)
    (sample : Samples w c b D T I G P) (src : Source w c T G)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (tb : Two b) (cb : FuncSpace w b c) (win : Wins w A I True)
    (table : LotteryTable w c T) (hn : n ∈ᵐ w) (fu : App F n U) :
    OpenSquare w c U := by
  constructor
  · intro d hd'
    obtain ⟨r,t,_,_,hr,ht,o,_⟩ := (levels.2 n U fu d).1 hd'
    exact ⟨r,t,hr,ht,o⟩
  · intro r t _ _ rt
    obtain ⟨_,ht,p,V,rp,⟨i,j,k,l,di,sj,pk,pl,dec⟩,miss⟩ := (levels.at_pair zf fu).1 rt
    have mp := (sample.2 r p rp).1
    have iw := mp.1.domain pk
    have jw := mp.1.domain pl
    obtain ⟨_,E,diff,op⟩ := table.reply hn (mp.2 i k iw pk) (mp.2 j l jw pl) dec
    obtain ⟨a,ha,near⟩ := op.2 t ((diff t).2 ⟨ht,miss⟩)
    obtain ⟨d,sd,dw⟩ := hw.1.2 j jw
    obtain ⟨m,hm,play⟩ := sample.continuous src zf hw hd tb cb win rp dw
    refine ⟨m,a,hm,ha,?_⟩
    intro x y hx hy eq ey
    obtain ⟨u,xu⟩ := sample.1.total hx
    have eu := play x u hx xu eq
    have round : Round D T u n V :=
      ⟨i,j,k,l,di,sj,(eu i (sd.sub i sj.mem) k).1 pk,(eu j sd.mem l).1 pl,dec⟩
    exact (levels.at_pair zf fu).2 ⟨hx,hy,u,V,xu,round,((diff y).1 (near y hy ey)).2⟩

end IU844
