import IU846TraceStability

/-! Every tagged program has deterministic outputs wherever they occur.
Each individual result is compatible with every certificate on a suitable
neighborhood, without any totality assumption about other programs. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.Oracle
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {i j t f g e : M} {z : d.ZF}

theorem stableNode (bt : binary t) (k : ℕ) (st : stamp z k i j e)
    (a : action t (traced z t) i j f k)
    (ih : ∀ l, E l e → ∀ F, traced z t l F → stable z t l F) : stable z t e f := by
  have h := zf822 z
  have left := ih _ (smaller st).1
  have right := ih _ (smaller st).2
  match k with
  | 0 =>
    change f = t at a
    subst f
    have pg := binary_partialGraph h bt
    refine ⟨pg,?_⟩
    intro x y xy
    obtain ⟨n,nn,xn⟩ := (zf842 z).next ((nat822 z _).mp (pg.typed xy).1)
    refine ⟨n,nn,?_⟩
    intro u _ ag F tr v xv
    have eq : F = u := tr.invert st
    subst F
    exact pg.2 _ _ _ xy ((ag x ((succ822 _ _).mpr xn).self v).mp xv)
  | 1 | 2 | 3 | 4 =>
    simp only [action] at a
    refine ⟨a.1,?_⟩
    intro x y xy
    apply near.top z
    intro u _ F tr v xv
    have b := tr.invert st
    simp only [action] at b
    obtain ⟨nx,nv⟩ := b.1.typed xv
    exact a.1.2 _ _ _ xy ((a.2 x v nx nv).mpr ((b.2 x v nx nv).mp xv))
  | 5 =>
    obtain ⟨F,G,tf,tg,r⟩ := a
    refine ⟨r.1,?_⟩
    intro x y xy
    obtain ⟨nx,ny⟩ := r.1.typed xy
    obtain ⟨p,q,xp,xq,pq⟩ := (r.2 x y nx ny).mp xy
    apply (near.both z ((left _ tf).2 _ _ xp) ((right _ tg).2 _ _ xq)).mono
    rintro u _ ⟨sp,sq⟩ H tr v xv
    obtain ⟨A,B,ta,tb,b⟩ := tr.invert st
    obtain ⟨p',q',xp',xq',pq'⟩ := (b.2 x v nx (b.1.typed xv).2).mp xv
    obtain rfl := sp A ta _ xp'
    obtain rfl := sq B tb _ xq'
    exact pq.unique h pq'
  | 6 =>
    obtain ⟨F,G,tf,tg,r⟩ := a
    refine ⟨r.1,?_⟩
    intro x y xy
    obtain ⟨nx,ny⟩ := r.1.typed xy
    obtain ⟨p,xp,py⟩ := (r.2 x y nx ny).mp xy
    apply (near.both z ((right _ tg).2 _ _ xp) ((left _ tf).2 _ _ py)).mono
    rintro u _ ⟨sp,sy⟩ H tr v xv
    obtain ⟨A,B,ta,tb,b⟩ := tr.invert st
    obtain ⟨p',xp',py'⟩ := (b.2 x v nx (b.1.typed xv).2).mp xv
    obtain rfl := sp B tb _ xp'
    exact sy A ta _ py'
  | 7 =>
    obtain ⟨F,G,tf,tg,r⟩ := a
    refine ⟨r.1,?_⟩
    intro x y xy
    obtain ⟨nx,ny⟩ := r.1.typed xy
    apply (nearRec (left _ tf) (right _ tg) ((r.2 x y nx ny).mp xy)).mono
    intro u _ recur H tr v xv
    obtain ⟨A,B,ta,tb,b⟩ := tr.invert st
    exact recur _ _ ta tb _ ((b.2 x v nx (b.1.typed xv).2).mp xv)
  | _+8 =>
    obtain ⟨F,tf,r⟩ := a
    refine ⟨r.1,?_⟩
    intro x y xy
    obtain ⟨nx,ny⟩ := r.1.typed xy
    apply (nearSearch (left _ tf) ny ((r.2 x y nx ny).mp xy)).mono
    intro u _ search H tr v xv
    obtain ⟨A,ta,b⟩ := tr.invert st
    have nv := (b.1.typed xv).2
    exact search _ ta _ nv ((b.2 x v nx nv).mp xv)

theorem stableProgram (z : d.ZF) (bt : binary t) (ne : d.N e)
    (et : traced z t e f) : stable z t e f := by
  have : Nonempty M := ⟨d.z⟩
  let P (n : M) := ∀ i, E i n → ∀ F, traced z t i F → stable z t i F
  have defP : IU842.D₁ P := by
    unfold IU842.D₁ P
    apply IU842.D.all
    apply IU842.D.imp
    · fm
    apply IU842.D.all
    apply IU842.D.imp
    · tfm
    apply stableForm <;> solveCoords
  have all : ∀ n, d.N n → P n := by
    apply (zf842 z).induct _ defP
    · exact fun _ e => ((z.empty _).mp e).elim
    intro n m _ nm ih i im F tr
    rcases (nm i).mp im with a|rfl
    · exact ih i a F tr
    obtain ⟨A,ta,ia⟩ := tr
    obtain ⟨u,v,k,_,st,r⟩ := ta _ _ ia
    exact stableNode bt k st (r.weaken (fun _ _ x => ⟨A,ta,x⟩)) ih
  obtain ⟨n,nn,en⟩ := (zf842 z).next ne
  exact all n nn _ ((en e).mpr (.inr rfl)) f et

end IU846.Machine
