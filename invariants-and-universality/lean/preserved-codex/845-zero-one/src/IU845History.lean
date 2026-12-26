import IU845Clock
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

def ReadMove (a b σ h v : M) :=
  ∃ n i x y, At a n i ∧ (∀ k, k ∈ₘ i ↔ ∃ u, At h k u) ∧
    At σ y x ∧ At x n v ∧ ∀ j k, At b j k → k ∈ₘ i → ∀ u, At y j u ↔ At h k u

def Earlier (a b : M) (first : Prop) :=
  ∀ n i j k, At a n i → At b j k → (j ∈ₘ n ∨ (¬ first ∧ j = n)) → k ∈ₘ i

variable {σ H : M} {first : Prop}

theorem readUnique (Z : ZF M) (hw : Omega w) (ma : Plays w a) (mb : Plays w b)
    (inj : InjectiveGraph a) (early : Earlier a b first) (st : Strategy w σ first)
    (r : ReadMove a b σ h x) (s : ReadMove a b σ h y) : x = y := by
  obtain ⟨n,i,u,v,ni,dom,vu,nx,e⟩ := r
  obtain ⟨m,j,t,q,mj,dom',qt,my,e'⟩ := s
  obtain rfl := Z.ext i j (fun k => (dom k).trans (dom' k).symm)
  obtain rfl := inj _ _ _ ni mj
  have eq (l : M) (lw : l ∈ₘ w) (p : l ∈ₘ n ∨ (¬ first ∧ l = n)) : SameMove l v q := by
    obtain ⟨k,lk⟩ := Graph.get mb lw
    have ki := early n i l k ni lk p
    exact fun r => (e l k lk ki r).trans (e' l k lk ki r).symm
  have nw := (Graph.pair ma ni).1
  have same' := st.2 v q u t n vu qt nw
    (fun l ln => eq l ((sameZF Z).natSub
      hw nw l ln) (.inl ln))
    ((Classical.em first).imp_right fun h => eq n nw (.inr ⟨h,rfl⟩))
  exact Graph.uniq (st.1.pair qt).2 ((same' x).mp nx) my

theorem historyStrategy (Z : ZF M) (hw : Omega w) (ma : Plays w a) (mb : Plays w b)
    (inj : InjectiveGraph a) (early : Earlier a b first) (st : Strategy w σ first)
    (_hh : IU844.Histories w H) :
    ∃ s, IU844.Maps s H w ∧ ∀ h v, h ∈ₘ H → ReadMove a b σ h v → At s h v := by
  obtain ⟨z,_,zw⟩ := hw.1.1
  let R (h v : M) := ReadMove a b σ h v ∨ (v = z ∧ ¬ ∃ u, ReadMove a b σ h u)
  have d : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by unfold R ReadMove; by_formula
  obtain ⟨s,ms,e⟩ := Z.formGraph H R (fun v => v ∈ₘ w) d (by
    intro h _
    by_cases ok : ∃ u, ReadMove a b σ h u
    · obtain ⟨u,ru⟩ := ok
      exact ⟨u,.inl ru,fun v rv => rv.elim (fun r => readUnique Z hw ma mb inj early st r ru)
        (fun bad => (bad.2 ⟨u,ru⟩).elim)⟩
    exact ⟨z,.inr ⟨rfl,ok⟩,fun v rv => rv.elim (fun r => (ok ⟨v,r⟩).elim) And.left⟩)
    (by
      rintro h _ v (⟨n,_,x,y,_,_,yx,nv,_⟩ | ⟨rfl,_⟩)
      · exact (Graph.pair (st.1.pair yx).2 nv).2
      · exact zw)
  exact ⟨s,maps.mp ms,fun h v hH r => (e h hH v).mpr (.inl r)⟩

theorem reconstruct (Z : ZF M) (hw : Omega w) (ma : Plays w a) (mb : Plays w b)
    (inj : InjectiveGraph a) (early : Earlier a b first) (st : Strategy w σ first)
    (turn : ∀ n i, At a n i → (IU844.Even w i ↔ first)) :
    ∃ s, (∃ H, IU844.Histories w H ∧ IU844.Maps s H w) ∧
      ∀ p x y, Plays w p → Plays w x → Plays w y → Column a p x → Column b p y →
        IU844.Follows w s p first → At σ y x := by
  obtain ⟨H,hh⟩ := (sameZF Z).histories hw
  obtain ⟨s,ms,read⟩ := historyStrategy Z hw ma mb inj early st hh
  refine ⟨s,⟨H,hh,ms⟩,?_⟩
  intro p x y mp mx my cx cy follow
  obtain ⟨t,yt⟩ := st.1.get my
  have mt := (st.1.pair yt).2
  suffices t = x from this ▸ yt
  apply Z.playEq mt mx
  intro n nw
  obtain ⟨i,ni⟩ := Graph.get ma nw
  have iw := (Graph.pair ma ni).2
  obtain ⟨h,mh,ph⟩ := (sameZF Z).initial (maps.mp mp) ((sameZF Z).natSub hw iw)
  obtain ⟨v,nv⟩ := Graph.get mt nw
  have r : ReadMove a b σ h v := by
    refine ⟨n,i,t,y,ni,?_,yt,nv,?_⟩
    · exact fun k => ⟨fun ki => mh.1.total ki,fun ⟨_,kv⟩ => mh.1.domain kv⟩
    · exact fun j k jk ki u => (cy j k jk u).trans (ph k ki u).symm
  have pv := follow i iw (turn n i ni) h mh ph v (read h v ((hh h).mpr ⟨i,iw,mh⟩) r)
  have xv := (cx n i ni v).mpr pv
  exact fun u => ⟨fun e => Graph.uniq mt nv e ▸ xv,fun e => Graph.uniq mx xv e ▸ nv⟩
end IU845.Join
