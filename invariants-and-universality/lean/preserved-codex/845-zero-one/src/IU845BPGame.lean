import IU845BPModel
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}
namespace Category
attribute [local instance] modelBP
variable {P V H K z' : M}

theorem sameAt (fx : Plays w x) (fy : Plays w y) (iw : i ∈ₘ w) :
    IU.SmallTests.SameAt x y i ↔ SameMove i x y := by
  constructor
  · intro h
    obtain ⟨a,ia⟩ := Graph.get fx iw
    obtain ⟨b,ib⟩ := Graph.get fy iw
    exact fun k => ⟨fun ik => h k b (get.mp ik) (get.mp ib) ▸ ib,
      fun ik => h a k (get.mp ia) (get.mp ik) ▸ ia⟩
  · intro h a b ia ib
    exact Graph.uniq fy ((h a).mp (get.mpr ia)) (get.mpr ib)

theorem adBP (Z : ZF M) (hw : Omega w) (ad : AD w) : IU.SmallTests.AD w := by
  intro r p A hr hp ha
  have eq (x : M) : x ∈ₘ r ↔ Plays w x :=
    (hr x).trans (maps.trans mapsBP).symm
  have sub : ∀ t, t ∈ₘ A → ∃ x y, Plays w x ∧ Plays w y ∧ OP x y t := by
    intro t ta
    obtain ⟨x,y,xr,yr,o⟩ := (hp t).mp (ha _ ta)
    exact ⟨x,y,(eq x).mp xr,(eq y).mp yr,op.mpr o⟩
  have out {s} (h : Graph s (Plays w) (Plays w)) : IU.SmallTests.MapTo s r r :=
    mapsBP.mp ⟨graph h eq,fun _ _ _ xa => (eq _).mpr (h.pair xa).2⟩
  have causal {s x y a b i} {first : Prop} (st : Strategy w s first)
      (xa : IU.SmallTests.Get s x a) (yb : IU.SmallTests.Get s y b) (iw : i ∈ₘ w)
      (ag : IU.SmallTests.AgreeBefore x y i) (h : first ∨ IU.SmallTests.SameAt x y i) :
      IU.SmallTests.SameAt a b i := by
    have sx := get.mpr xa
    have sy := get.mpr yb
    obtain ⟨px,pa⟩ := st.1.pair sx
    obtain ⟨py,pb⟩ := st.1.pair sy
    exact (sameAt pa pb iw).mpr (st.2 x y a b i sx sy iw
      (fun j ji => (sameAt px py (Z.transOmega hw i iw j ji)).mp (ag j ji))
      (h.imp_right (sameAt px py iw).mp))
  rcases ad A sub with ⟨s,st,win⟩|⟨s,st,win⟩
  · exact .inl ⟨s,⟨out st.1,fun _ _ _ _ _ xa yb iw ag => causal st xa yb iw ag (.inl trivial)⟩,
      fun y x yx => get.mp (win y x (get.mpr yx))⟩
  · exact .inr ⟨s,⟨out st.1,fun _ _ _ _ _ xa yb iw ag h => causal st xa yb iw ag (.inr h)⟩,
      fun x y xy h => win x y (get.mpr xy) (get.mpr h)⟩

theorem cantorBP (hc : IU844.Cantor w c) : IU.SmallTests.CantorSpace c w := by
  obtain ⟨b,t,fs⟩ := hc
  exact ⟨b,t,fun x => (fs x).trans mapsBP⟩

theorem extendsPrefix (_Z : ZF M) (hs : IU844.Graph s n) (sx : Sub s x)
    (gx : IU844.Graph x w) : IU844.PrefixEq s x n := by
  intro i hi v
  have sv {u : M} (e : At s i u) : At x i u := by
    obtain ⟨p,ps,op⟩ := e
    exact ⟨p,sx p ps,op⟩
  obtain ⟨u,iu⟩ := hs.total hi
  exact ⟨fun e => sv e,fun e => gx.unique (sv iu) e ▸ iu⟩

theorem insidePrefix (Z : ZF M) (hs : IU844.Graph s n) (pref : IU844.PrefixEq s x n) :
    Sub s x := by
  intro p ps
  obtain ⟨i,u,hi,e⟩ := hs.1 p ps
  obtain ⟨t,tx,o⟩ := (pref i hi u).mp ⟨p,ps,e⟩
  exact Z.uniqueOP o e ▸ tx

theorem word (hs : IU.SmallTests.Word s w) : ∃ n, n ∈ₘ w ∧ IU844.Graph s n := by
  obtain ⟨b,n,_,nw,h⟩ := hs
  exact ⟨n,nw,(mapsBP.mpr h).1⟩
end Category
end IU845.Join
