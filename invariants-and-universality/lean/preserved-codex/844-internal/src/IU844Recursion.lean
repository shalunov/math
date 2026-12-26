import IU844Read
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w n m a b x y f g H : M}
set_option maxHeartbeats 9500000

theorem ZF.mapsSpace (zf : ZF M) (x y : M) : ∃ S, FuncSpace x y S := by
  obtain ⟨p,hp⟩ := zf.product x y
  obtain ⟨u,hu⟩ := zf.power p
  obtain ⟨s,hs⟩ := zf.sep (fun f => Maps f x y) u (by apply FO.maps <;> inside)
  refine ⟨s,fun f => (hs f).trans ⟨And.right,fun h => ⟨(hu f).2 ?_,h⟩⟩⟩
  intro t ht
  obtain ⟨i,k,hi,ho⟩ := h.1.1 t ht
  exact (hp t).2 ⟨i,k,hi,h.2 i k hi ⟨t,ht,ho⟩,ho⟩

theorem ZF.histories (zf : ZF M) (hw : Omega w) : ∃ H, Histories w H := by
  obtain ⟨p,hp⟩ := zf.product w w
  obtain ⟨u,hu⟩ := zf.power p
  obtain ⟨s,hs⟩ := zf.sep (fun f => ∃ i, i ∈ᵐ w ∧ Maps f i w) u (by
    repeat' first | apply FO.maps | in_step)
  refine ⟨s,fun f => (hs f).trans ⟨And.right,fun h => ⟨(hu f).2 ?_,h⟩⟩⟩
  intro t ht
  obtain ⟨i,hi,mf⟩ := h
  obtain ⟨j,k,hj,ho⟩ := mf.1.1 t ht
  exact (hp t).2 ⟨j,k,zf.natSub hw hi j hj,mf.2 j k hj ⟨t,ht,ho⟩,ho⟩

theorem ZF.initial (zf : ZF M) (hf : Maps f a b) (hn : Sub n a) :
    ∃ s, Maps s n b ∧ PrefixEq s f n := by
  obtain ⟨s,hs,hp⟩ := zf.restrict hf.1 hn
  exact ⟨s,⟨hs,fun i k hi hk => hf.2 i k (hn i hi) ((hp i hi k).1 hk)⟩,hp⟩

theorem ZF.append (zf : ZF M) (hf : Maps f n b) (s : Succ n m) (hx : x ∈ᵐ b) :
    ∃ g, Maps g m b ∧ PrefixEq g f n ∧ App g n x := by
  let R := fun i y => App f i y ∨ (i = n ∧ y = x)
  have dR : Internal₂ R := by
    intro α i j hi hj
    unfold R
    inside
  have tR : ∀ i, i ∈ᵐ m → ∃! j, R i j := by
    intro i hi
    rcases (s i).1 hi with h|rfl
    · obtain ⟨j,hj,un⟩ := hf.1.2 i h
      refine ⟨j,.inl hj,?_⟩
      rintro y (hy|⟨rfl,_⟩)
      · exact un y hy
      · exact absurd h (zf.not_mem_self _)
    · refine ⟨x,.inr ⟨rfl,rfl⟩,?_⟩
      rintro y (hy|⟨_,e⟩)
      · exact absurd (hf.1.domain hy) (zf.not_mem_self _)
      · exact e
  obtain ⟨g,hg,rep⟩ := zf.graphOf R m dR tR
  refine ⟨g,⟨hg,?_⟩,?_,(rep n x).2 ⟨s.mem,.inr ⟨rfl,rfl⟩⟩⟩
  · intro i y _ hy
    rcases ((rep i y).1 hy).2 with h|⟨_,rfl⟩
    · exact hf.2 i y (hf.1.domain h) h
    · exact hx
  · intro i hi y
    rw [rep]
    refine ⟨?_,fun hy => ⟨s.sub i hi,.inl hy⟩⟩
    rintro ⟨_,hy|⟨rfl,_⟩⟩
    · exact hy
    · exact absurd hi (zf.not_mem_self _)

def Internal₃ (R : M → M → M → Prop) : Prop :=
  ∀ {α : Type} {i s k : (α → M) → M}, TermD i → TermD s → TermD k →
    PredD (fun v => R (i v) (s v) (k v))

def Rule (w : M) (R : M → M → M → Prop) : Prop :=
  ∀ i s, i ∈ᵐ w → Maps s i w → ∃! k, k ∈ᵐ w ∧ R i s k

def Run (w : M) (R : M → M → M → Prop) (n p : M) : Prop :=
  Maps p n w ∧ ∀ i s k, i ∈ᵐ n → Maps s i w → PrefixEq s p i → App p i k → R i s k

variable {R : M → M → M → Prop}
theorem Run.internal (w : M) (d : Internal₃ R) : Internal₂ (Run w R) := by
  intro α x y hx hy
  unfold Run
  repeat' first | apply d | apply FO.pref | apply FO.maps | in_step

theorem Rule.finite (rule : Rule w R) (zf : ZF M) (hw : Omega w)
    (d : Internal₃ R) (hn : n ∈ᵐ w) : ∃ p, Run w R n p := by
  have dP : PredD (fun v : Fin 1 → M => ∃ p, Run w R (v 0) p) :=
    FO.ex (F := fun v p => Run w R (v 0) p) (Run.internal w d (FO.proj _) (FO.proj _))
  refine zf.inductionOn hw (fun i => ∃ p, Run w R i p) dP ?_ ?_ n hn
  · intro z hz
    refine ⟨z,⟨⟨fun i hi => absurd hi (hz i),fun i hi => absurd hi (hz i)⟩,
      fun i _ hi => absurd hi (hz i)⟩,fun i _ _ hi => absurd hi (hz i)⟩
  · rintro i j hi s ⟨p,hp⟩
    obtain ⟨k,⟨hk,hr⟩,_⟩ := rule i p hi hp.1
    obtain ⟨q,mq,e,ak⟩ := zf.append hp.1 s hk
    refine ⟨q,mq,?_⟩
    intro l t v hl mt et av
    rcases (s l).1 hl with hli|rfl
    · exact hp.2 l t v hli mt (et.trans (e.shorten (zf.transitiveNat hw hi l hli)))
        ((e l hli v).1 av)
    · obtain rfl := zf.graph_ext mt.1 hp.1.1 (et.trans e)
      obtain rfl := mq.1.unique av ak
      exact hr

theorem Rule.agree (rule : Rule w R) (zf : ZF M) (hw : Omega w)
    (hn : n ∈ᵐ w) (hm : m ∈ᵐ w) (hf : Run w R n f) (hg : Run w R m g)
    {i : M} (hin : i ∈ᵐ n) (him : i ∈ᵐ m) (x : M) :
    App f i x ↔ App g i x := by
  let Good := fun j => j ∈ᵐ n → j ∈ᵐ m → ∀ k, App f j k ↔ App g j k
  have hd : PredD (fun v : Fin 1 → M => Good (v 0)) := by
    unfold Good
    inside
  obtain ⟨D,hD⟩ := zf.sep (fun i => ¬ Good i) w (FO.neg hd)
  suffices good : Good i from good hin him x
  by_contra no
  obtain ⟨j,hj,minj⟩ := zf.minimum hw (s := D) (fun k h => ((hD k).1 h).1)
    ⟨i,(hD i).2 ⟨zf.natSub hw hn i hin,no⟩⟩
  obtain ⟨hjw,bad⟩ := (hD j).1 hj
  apply bad
  intro h1 h2 k
  have sjn := zf.transitiveNat hw hn j h1
  have sjm := zf.transitiveNat hw hm j h2
  obtain ⟨s,ms,es⟩ := zf.initial hf.1 sjn
  have eg : PrefixEq s g j := by
    intro l hl a
    have gl : Good l := by
      by_contra h
      exact zf.not_mem_self l (minj l ((hD l).2 ⟨zf.natSub hw hjw l hl,h⟩) l hl)
    exact (es l hl a).trans (gl (sjn l hl) (sjm l hl) a)
  obtain ⟨u,hu⟩ := hf.1.1.total h1
  obtain ⟨v,hv⟩ := hg.1.1.total h2
  have uv := (rule j s hjw ms).unique
    (y₁ := u) (y₂ := v)
    ⟨hf.1.2 j u h1 hu,hf.2 j s u h1 ms es hu⟩ ⟨hg.1.2 j v h2 hv,hg.2 j s v h2 ms eg hv⟩
  subst v
  exact ⟨fun h => hf.1.1.unique hu h ▸ hv,fun h => hg.1.1.unique hv h ▸ hu⟩

theorem Rule.play (rule : Rule w R) (zf : ZF M) (hw : Omega w)
    (d : Internal₃ R) : ∃ p, Run w R w p := by
  let P := fun i k => ∃ n s, n ∈ᵐ w ∧ i ∈ᵐ n ∧ Run w R n s ∧ App s i k
  have dP : Internal₂ P := by
    intro α x y hx hy
    have dr : Internal₂ (Run w R) := Run.internal w d
    unfold P
    repeat' first | apply dr | in_step
  have tP : ∀ i, i ∈ᵐ w → ∃! k, P i k := by
    intro i hi
    obtain ⟨n,en,hn⟩ := hw.1.2 i hi
    obtain ⟨s,hs⟩ := rule.finite zf hw d hn
    obtain ⟨k,hk⟩ := hs.1.1.total en.mem
    refine ⟨k,⟨n,s,hn,en.mem,hs,hk⟩,?_⟩
    rintro l ⟨m,t,hm,him,ht,hl⟩
    exact hs.1.1.unique ((rule.agree zf hw hm hn ht hs him en.mem l).1 hl) hk
  obtain ⟨p,hp,rep⟩ := zf.graphOf P w dP tP
  refine ⟨p,⟨hp,?_⟩,?_⟩
  · intro i k _ a
    obtain ⟨_,n,s,_,hin,hs,hk⟩ := (rep i k).1 a
    exact hs.1.2 i k hin hk
  · intro i t k hi mt eq app
    obtain ⟨_,n,s,hn,hin,hs,hk⟩ := (rep i k).1 app
    refine hs.2 i t k hin mt ?_ hk
    intro j hj v
    have hjn := zf.transitiveNat hw hn i hin j hj
    have hjw := zf.natSub hw hi j hj
    refine (eq j hj v).trans ⟨?_,fun a => (rep j v).2 ⟨hjw,n,s,hn,hjn,hs,a⟩⟩
    intro a
    obtain ⟨_,m,u,hm,hjm,hu,hv⟩ := (rep j v).1 a
    exact (rule.agree zf hw hm hn hu hs hjm hjn v).1 hv

end IU844
