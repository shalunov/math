import IU4102OffsetRoute
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def Located (w L W i D k n r j : V) : Prop :=
  ∃ paths p, val D i paths ∧ val paths k p ∧ PhysicalLocation w L W i p n r j

def locatedF (w L W i D k n r j : Nat) : F :=
  ex <| ex <| both (valF (D+2) (i+2) 1) <| both (valF 1 (k+2) 0) <|
    ex <| ex <| both (relF (L+4) (i+4) (n+4) (r+4)) <|
    both (physicalPrefixF (w+4) 2 (n+4) 1) <| both (valF (W+4) (r+4) 0) (valF 0 1 (j+4))

theorem locatedS (s : Nat → V) (w L W i D k n r j : Nat) :
    sat (locatedF w L W i D k n r j) s ↔
      Located (s w) (s L) (s W) (s i) (s D) (s k) (s n) (s r) (s j) := by
  simp only [locatedF,Located,PhysicalLocation,exS,andS,valS,relS,physicalPrefixS,push]

theorem FixedBank.locationUnique (H : ZF V)
    {w a L W C E P A G K M X B i D k n r j s l : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (lad : ladder w a L) (ia : i ∈ a) (li : lim i) (dx : D ∈ X)
    (p : Located w L W i D k n r j) (q : Located w L W i D k n s l) :
    r = s ∧ j = l := by
  obtain ⟨f,x,df,kx,px⟩ := p
  obtain ⟨g,y,dg,ky,py⟩ := q
  have rd := (h.raw D).mp dx
  have eg := unique rd.family dg df
  subst g
  have ey := unique (rd.limit i f df li) ky kx
  subst y
  exact physicalLocationUnique H hw lad (h.layout.words i ia li) px py

theorem FixedBank.locateRung (H : ZF V)
    {w a L W C E P A G K M X B i D J f k x n t : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (ia : i ∈ a) (li : lim i) (dj : val B D J) (jf : val J i f)
    (kx : val f k x) (nt : val x n t) :
    ∃ r j g, Located w L W i D k n r j ∧ rel L i n r ∧ val J r g ∧ val g j t ∧ j ∈ w := by
  obtain ⟨R,pr,_,st⟩ := ((h.eval D J).mp dj).2.2 i f ia jf
  rcases st with ⟨e,_⟩|⟨_,⟨z,_⟩|⟨b,s,_⟩|⟨_,paths,dp,rs⟩⟩
  · exact (noSelfMem H a (e ▸ ia)).elim
  · exact (li.1 z).elim
  · exact (li.2 ⟨b,s⟩).elim
  obtain ⟨_,p,kp,hp⟩ := (rs.2 k x).mp kx
  obtain ⟨_,r,v,c,g,j,nr,pv,rc,vj,rg,jt⟩ := (hp.2 n t).mp nt
  have jg := ((valPast pr).mp rg).2
  exact ⟨r,j,g,⟨paths,p,dp,kp,v,c,nr,pv,rc,vj⟩,nr,jg,jt,(typed (h.typedAt dj jg) jt).1⟩

theorem FixedBank.obtainLocation (H : ZF V)
    {w a L W C E Q P A G K M X B i D k n : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (tw : tower w a L C E Q)
    (ia : i ∈ a) (li : lim i) (dx : D ∈ X) (kw : k ∈ w) (nw : n ∈ w) :
    ∃ r j, Located w L W i D k n r j ∧ rel L i n r ∧ j ∈ w := by
  obtain ⟨J,dj⟩ := total h.family dx
  obtain ⟨f,jf⟩ := total ((h.eval D J).mp dj).2.1 ia
  have gf := h.typedAt dj jf
  obtain ⟨x,kx⟩ := total gf kw
  have gx := ((limitDiagramRow tw (.inl ia) li x).mp (typed gf kx).2).1
  obtain ⟨t,nt⟩ := total gx ((h.layout.omegaSlots i ia li n).mpr nw)
  obtain ⟨r,j,_,loc,nr,_,_,jw⟩ := h.locateRung H ia li dj jf kx nt
  exact ⟨r,j,loc,nr,jw⟩

end IU4102.Native
