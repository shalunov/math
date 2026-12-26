import IU844FiniteGame
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w i j k l n m a b c d e f g X Y Z : M}
set_option maxHeartbeats 23000000
set_option maxRecDepth 6800

theorem ZF.byInjection (zf : ZF M) (hw : Omega w) (iw : i ∈ᵐ w) (jw : j ∈ᵐ w)
    (ij : Injection i j) : Sub i j := by
  apply (zf.natLE hw iw jw).2
  rcases zf.trichotomy hw iw jw with h|h|h
  · exact .inl h
  · exact .inr h
  · exact False.elim (zf.noLarger hw jw iw h ij)

theorem Equip.trans (e : Equip X Y) (p : Equip Y Z) (zf : ZF M) : Equip X Z := by
  obtain ⟨f,⟨mf,of'⟩,if'⟩ := e
  obtain ⟨g,⟨mg,og⟩,ig⟩ := p
  obtain ⟨h,mh,comp⟩ := mf.compose mg zf
  refine ⟨h,⟨mh,?_⟩,?_⟩
  · intro z hz
    obtain ⟨y,hy,gy⟩ := og z hz
    obtain ⟨x,hx,fx⟩ := of' y hy
    exact ⟨x,hx,comp x y z fx gy⟩
  · intro x y z hx hy
    obtain ⟨a,xa⟩ := mf.1.total (mh.1.domain hx)
    obtain ⟨b,yb⟩ := mf.1.total (mh.1.domain hy)
    obtain ⟨u,au⟩ := mg.1.total (mf.2 x a (mf.1.domain xa) xa)
    obtain ⟨v,bv⟩ := mg.1.total (mf.2 y b (mf.1.domain yb) yb)
    obtain rfl := mh.1.unique hx (comp _ _ _ xa au)
    obtain rfl := mh.1.unique hy (comp _ _ _ yb bv)
    obtain rfl := ig a b z au bv
    exact if' x y a xa yb

theorem Equip.unique (e : Equip i X) (p : Equip j X) (zf : ZF M)
    (hw : Omega w) (iw : i ∈ᵐ w) (jw : j ∈ᵐ w) : i = j :=
  zf.extSub (zf.byInjection hw iw jw (p.into e zf)) (zf.byInjection hw jw iw (e.into p zf))

theorem FiniteIn.equip (p : FiniteIn w X) (zf : ZF M) (hw : Omega w)
    (xy : Injection X Y) (yx : Injection Y X) : Equip X Y := by
  obtain ⟨i,iw,ei⟩ := p
  obtain ⟨j,jw,ej⟩ := finiteBelow zf hw ⟨i,iw,ei⟩ yx
  have ij := zf.byInjection hw iw jw
    ((ei.embeds.trans xy zf).trans (ej.inverse zf).embeds zf)
  have ji := zf.byInjection hw jw iw
    ((ej.embeds.trans yx zf).trans (ei.inverse zf).embeds zf)
  obtain rfl := zf.extSub ij ji
  exact (ei.inverse zf).trans ej zf

theorem NAdd.flip (p : NAdd i j k) : NAdd j i k := by
  obtain ⟨A,B,d,u,hx,hy⟩ := p
  exact ⟨B,A,fun x xb xa => d x xa xb,fun x => (u x).trans or_comm,hy,hx⟩

theorem NAdd.zero (zf : ZF M) (i : M) (e : EmptySet j) : NAdd i j i := by
  refine ⟨i,j,fun x _ => e x,fun x => ⟨Or.inl,?_⟩,zf.equipSelf _,zf.equipSelf _⟩
  exact fun h => h.resolve_right (e x)

theorem NAdd.succ (p : NAdd i j k) (zf : ZF M)
    (sj : Succ j b) (sk : Succ k c) : NAdd i b c := by
  obtain ⟨A,B,d,u,ea,eb⟩ := p
  obtain ⟨X,hX⟩ := zf.adjoin B k
  have ka : ¬ k ∈ᵐ A := fun h => zf.not_mem_self k ((u k).2 (.inl h))
  have kb : ¬ k ∈ᵐ B := fun h => zf.not_mem_self k ((u k).2 (.inr h))
  refine ⟨A,X,?_,?_,ea,eb.extend zf sj kb hX⟩
  · intro x xa xx
    rcases (hX x).1 xx with p|rfl
    · exact d x xa p
    · exact ka xa
  · intro x
    rw [sk x,u x,hX x,or_assoc]

theorem ZF.addExists (zf : ZF M) (hw : Omega w) (iw : i ∈ᵐ w) (jw : j ∈ᵐ w) :
    ∃! k, k ∈ᵐ w ∧ NAdd i j k := by
  let P := fun j => ∃ k, k ∈ᵐ w ∧ NAdd i j k
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    repeat' first | apply FO.add | in_step
  have ex : P j := by
    refine zf.inductionOn hw P dp (fun z e => ⟨i,iw,NAdd.zero zf i e⟩) ?_ j jw
    rintro a b _ sb ⟨x,xw,sum⟩
    obtain ⟨y,sy,yw⟩ := hw.1.2 x xw
    exact ⟨y,yw,sum.succ zf sb sy⟩
  obtain ⟨k,kw,pk⟩ := ex
  exact ⟨k,⟨kw,pk⟩,fun u h => h.2.unique pk zf hw h.1 kw⟩

theorem NAdd.equip (p : NAdd i j k) (zf : ZF M) (hw : Omega w)
    (kw : k ∈ᵐ w) (ei : Equip i X) (ej : Equip j Y)
    (dis : Disj X Y) (un : Union X Y Z) : Equip k Z := by
  have q : NAdd i j Z := ⟨X,Y,dis,un,ei,ej⟩
  exact FiniteIn.equip ⟨k,kw,zf.equipSelf _⟩ zf hw (p.inject q zf) (q.inject p zf)

theorem FiniteIn.union (p : FiniteIn w X) (q : FiniteIn w Y) (zf : ZF M) (hw : Omega w)
    (dis : Disj X Y) (un : Union X Y Z) : FiniteIn w Z := by
  obtain ⟨i,iw,ei⟩ := p
  obtain ⟨j,jw,ej⟩ := q
  obtain ⟨k,⟨kw,sum⟩,_⟩ := zf.addExists hw iw jw
  exact ⟨k,kw,sum.equip zf hw kw ei ej dis un⟩
end IU844
