import IU11121Bisim

/-! The ground certificate predicate is the actual quotient equality
test. Extensionality follows using the two forced inclusion formulas. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}

variable (A : Presentation R) {p q a b c : V.obj}

theorem close (hp : R.valid p)
    (f : Forward R (Bisim V A.edges) p a b)
    (g : Forward R (Bisim V A.edges) p b a) : Bisim V A.edges p a b := by
  let e := push A.edges (push p (push a (V.env b)))
  let L := fun (s : ℕ → V.obj) r x y =>
    Bisim V (s 0) r x y ∨ (r = s 1 ∧ x = s 2 ∧ y = s 3)
  have incl {r x y : V.obj} (h : Forward R (Bisim V A.edges) r x y) :
      Forward R (L e) r x y := by
    intro s z k w
    obtain ⟨q,v,l,u,i⟩ := h _ _ k w
    exact ⟨q,v,l,u,Or.inl i⟩
  refine coinduct A L (fun ι i j k => (dBisim V (ι 0) i j k).either
    ((D.equal V i (ι 1)).both ((D.equal V j (ι 2)).both (D.equal V k (ι 3))))) e ?_
    hp (Or.inr ⟨rfl,rfl,rfl⟩)
  intro r x y hr m
  rcases m with h|⟨rfl,rfl,rfl⟩
  · have two := bisim_step A hr h
    exact ⟨incl two.1,incl two.2⟩
  · exact ⟨incl f,incl g⟩

theorem lower (m : Bisim V A.edges p a b) (l : Refines R q p) :
    Bisim V A.edges q a b := by
  obtain ⟨f,g⟩ := bisim_step A l.2.1 m
  exact close A l.1 (fun _ _ h => f _ _ (h.trans l)) (fun _ _ h => g _ _ (h.trans l))

theorem symmetric (hp : R.valid p) (m : Bisim V A.edges p a b) : Bisim V A.edges p b a :=
  close A hp (bisim_step A hp m).2 (bisim_step A hp m).1

theorem compose (hp : R.valid p) (m : Bisim V A.edges p a b)
    (n : Bisim V A.edges p b c) : Bisim V A.edges p a c := by
  let L := fun (s : ℕ → V.obj) p x y => ∃ z, Bisim V (s 0) p x z ∧ Bisim V (s 0) p z y
  let e := V.env A.edges
  have step {t u v w : V.obj} (h : R.valid t) (l : Bisim V A.edges t u v)
      (r : Bisim V A.edges t v w) : Forward R (L e) t u w := by
    intro q x le ex
    obtain ⟨i,y,iq,ey,xy⟩ := (bisim_step A h l).1 _ _ le ex
    obtain ⟨j,z,ji,ez,yz⟩ := (bisim_step A h r).1 _ _ (iq.trans le) ey
    exact ⟨j,z,ji.trans iq,ez,y,lower A xy ji,yz⟩
  refine coinduct A L ?_ e ?_ hp ⟨b,m,n⟩
  · intro ι i j k
    unfold L
    apply D.some
    exact (dBisim V (ι 0+1) (i+1) (j+1) 0).both (dBisim V (ι 0+1) (i+1) 0 (k+1))
  · rintro t u w h ⟨v,l,r⟩
    exact ⟨step h l r,step h (symmetric A h r) (symmetric A h l)⟩

theorem match_iff (hp : R.valid p) : Bisim V A.edges p a b ↔ Matches R p a b := by
  constructor
  · intro m
    obtain ⟨T,t,h⟩ := (witness_iff A).mp m
    exact .coded (self hp) h ⟨hp,t⟩
  · intro m
    induction m with
    | same t x =>
      refine coinduct A (fun _ _ u v => u = v) (fun _ _ i j => D.equal V i j)
        (V.env x) ?_ hp rfl
      rintro t u _ _ rfl
      constructor <;> exact fun _ _ l e => ⟨_,_,self l.1,e,rfl⟩
    | coded l h t => exact lower A ((witness_iff A).mpr ⟨_,t.2,h⟩) l
    | flip _ ih => exact symmetric A hp (ih hp)
    | chain _ _ i j => exact compose A hp (i hp) (j hp)

variable {G : Set V.obj} (g : Generic R G)

theorem subset_forces {a b : V.obj} (sub : ∀ z, g.mem z (g.name a) → g.mem z (g.name b)) :
    ∃ p ∈ G, Forward R (Bisim V A.edges) p a b := by
  let s := push a (V.env b)
  have sat : Formula.holds g.mem (g.name ∘ s) (Syntax.subset 0 1) := sub
  obtain ⟨p,hp,f⟩ := (g.truth _ _).mp sat
  refine ⟨p,hp,?_⟩
  intro q x l e
  obtain ⟨t,lt,w⟩ := f x q l
  have m : InName R t x a := ⟨x,e.mono lt,.same _ _⟩
  obtain ⟨r,rl,y,i,a'⟩ := w t (self lt.1) m
  exact ⟨r,y,rl.trans lt,i,(match_iff A rl.1).mpr a'⟩

include A in
theorem extensional (u v : g.Domain) (h : ∀ z, g.mem z u ↔ g.mem z v) : u = v := by
  revert h
  refine Quotient.inductionOn₂ u v ?_
  intro a b eq
  obtain ⟨p,hp,f⟩ := subset_forces A g (a := a) (b := b) (fun z => (eq z).mp)
  obtain ⟨q,hq,k⟩ := subset_forces A g (a := b) (b := a) (fun z => (eq z).mpr)
  obtain ⟨r,hr,rp,rq⟩ := g.directed _ hp _ hq
  exact g.name_eq.mpr ⟨r,hr,(match_iff A rp.1).mp (close A rp.1
    (fun _ _ l => f _ _ (l.trans rp)) (fun _ _ l => k _ _ (l.trans rq)))⟩

end IU11121.Extension
