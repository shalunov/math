import IU4101SharedTests
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

/-- Fixed ladder, fixed pairing table. Recomputing all the rows of the
chart in a larger universe extends the old graphs pointwise. The
induction uses the old graph as a parameter of *internal* separation. -/
theorem bankUp (H : ZF V) (h : ZF U) (e : Initial i)
    {w a J z o L C E Q F₀ : U} {C' E' Q' F₁ : V}
    (ha : ord (i a)) (tw : tower w a L C E Q)
    (tw' : tower (i w) (i a) (i L) C' E' Q') (lad : ladder (i w) (i a) (i L))
    (p : Bank w a J z o L C F₀) (q : Bank (i w) (i a) (i J) (i z) (i o) (i L) C' F₁)
    {j : U} (ja : j ∈ a) : ExtendsAt (i F₀) F₁ (i j) := by
  obtain ⟨D,m⟩ := sep H (i a) (fun k => ¬ ExtendsAt (i F₀) F₁ k)
    (.imp (extendsAtF 1 2 0) .bot) (push (i F₀) fun _ => F₁)
    (by intro; simp only [extendsAtS,sat,push,Not])
  apply Classical.byContradiction
  intro fail
  obtain ⟨k,kd,minimal⟩ := H.2.1 D (fun v => v (i j) ((m _).mpr ⟨(e.mem j a).mpr ja,fail⟩))
  obtain ⟨ka,bad⟩ := (m k).mp kd
  obtain ⟨l,la,rfl⟩ := (e.down a k).mp ka
  have ih (n : V) (nl : n ∈ i l) : ExtendsAt (i F₀) F₁ n :=
    Classical.byContradiction fun no => minimal n nl ((m n).mpr ⟨ha.1 _ ka n nl,no⟩)
  apply bad
  intro f g x y vf vg v
  obtain ⟨u,vu,rfl⟩ := e.value vf
  obtain ⟨r,s,t,rfl,rfl⟩ := e.back v
  obtain ⟨R,old,program⟩ := p.2 l u la vu
  obtain ⟨S,new,program'⟩ := q.2 _ g ka vg
  have st := (flatRead _ _ _ _ _ _ _ _ _).mp program
  have st' := (flatRead _ _ _ _ _ _ _ _ _).mp program'
  obtain ⟨cr,read⟩ := (st.2 r s).mp t
  have cr' := (towerAbsolute H h e tw tw' lad ha (.inl la)).1 r cr
  rcases read with ⟨z',rfl⟩|⟨pos,ws⟩
  · exact (st'.2 _ _).mpr ⟨cr',.inl ⟨(e.voidAbs l).mpr z',rfl⟩⟩
  obtain ⟨y,xy⟩ := total st'.1.1 cr'
  have wy : Weave (i w) (i J) (i z) (i o) (i L) (i l) S (i r) y :=
    ((st'.2 _ _).mp xy).2.elim (fun a' => (pos ((e.voidAbs l).mp a'.1)).elim) And.right
  have gs : graph (i s) (el (i w)) Bits := e.graphUp ws.1
    (fun _ u' => (e.mem _ _).mpr u') (fun _ u' => (bitsAbs e _).mpr u') (fun x => (e.down w x).mp)
  have sy : i s = y := by
    apply sameGraph H gs wy.1
    intro d b c ds dy
    obtain ⟨n,t',val',rfl,rfl⟩ := e.back ds
    obtain ⟨a',b',x',y',idx,vx,⟨j',f',low,fv,vf'⟩,bit⟩ := (ws.2 n t').mp val'
    obtain ⟨jl,fv'⟩ := (valPast old).mp fv
    have jl' := (e.mem _ _).mpr jl
    obtain ⟨g',gv⟩ := total q.1 (ha.1 _ ka _ jl')
    have below : Below (i L) (i l) (i a') (i j') :=
      low.imp (e.succAbs _ _).mpr (e.relAbs _ _ _ _).mpr
    have routed : Route (i L) (i l) S (i a') (i x') (i y') :=
      ⟨i j',g',below,(valPast new).mpr ⟨jl',gv⟩,
        ih _ jl' _ _ _ _ (e.valUp fv') gv (e.valUp vf')⟩
    exact unique wy.1 ((wy.2 _ _).mpr ⟨i a',i b',i x',i y',atUp e idx,
      e.valUp vx,routed,e.valUp bit⟩) dy
  exact sy.symm ▸ xy

theorem showsAbs (e : Initial i) {w J z o C c F₀ f T : U} {C' F₁ g T' : V}
    (grid : Grid w J z o) (grid' : Grid (i w) (i J) (i z) (i o))
    (up : ExtendsAt (i F₀) F₁ (i c)) (vf : val F₀ c f) (vg : val F₁ (i c) g)
    (iso : Iso C z c f) (iso' : Iso C' (i z) (i c) g)
    (sh : Shows w J z o f T) (sh' : Shows (i w) (i J) (i z) (i o) g T')
    (y : U) (cy : row C c y) (j : U) (jw : j ∈ w) :
    row T' (i j) (i y) ↔ row T j y := by
  obtain ⟨r,yr⟩ := total iso.1 cy
  obtain ⟨n,b,idx⟩ := grid.unpair jw
  have yr' := up _ _ _ _ (e.valUp vf) vg (e.valUp yr)
  exact (sh' _ _ ((e.mem _ _).mpr jw)).trans ((readBit grid' iso' (atUp e idx) yr').trans
    ((e.valAbs _ _ _).trans ((readBit grid iso idx yr).symm.trans (sh _ _ jw).symm)))
end IU4101.Charts
