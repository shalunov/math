import IU846Syntax

/-! A certified derivation uses an internal table of pairs (program,graph).
Indices decrease along all dependencies. The operation clauses use the
literal partial graphs and traces of the old closure. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal (nat app mem zero succ)
open IU822Internal.Oracle
open IU842 (NN D Coord)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K i j p q e r f g t x y A B : M}
variable {z : d.ZF} {k : ℕ}

def action (t : M) (E : M → M → Prop) (i j f : M) : ℕ → Prop
  | 0 => f = t
  | 1 => realizes f (fun _ y => zero y)
  | 2 => realizes f succ
  | 3 => realizes f (fun p x => ∃ y, pairCode x y p)
  | 4 => realizes f (fun p y => ∃ x, pairCode x y p)
  | 5 => ∃ a b, E i a ∧ E j b ∧ realizes f
      (fun x y => ∃ u v, app a x u ∧ app b x v ∧ pairCode u v y)
  | 6 => ∃ a b, E i a ∧ E j b ∧ realizes f
      (fun x y => ∃ u, app b x u ∧ app a u y)
  | 7 => ∃ a b, E i a ∧ E j b ∧ realizes f (precRun a b)
  | _+8 => ∃ a, E i a ∧ realizes f (searchRun a)

def node (z : d.ZF) (t : M) (E : M → M → Prop) (e f : M) :=
  ∃ i j, ∃ k : ℕ, k < 9 ∧ stamp z k i j e ∧ action t E i j f k

def table (z : d.ZF) (t A : M) := ∀ e f, ap A e f → node z t (ap A) e f

def traced (z : d.ZF) (t e f : M) := ∃ A, table z t A ∧ ap A e f

theorem action.weaken {C R : M → M → Prop} (a : action t C i j f k)
    (inc : ∀ u v, C u v → R u v) : action t R i j f k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => exact a
  | 5 | 6 | 7 =>
    obtain ⟨u,v,iu,jv,r⟩ := a
    exact ⟨u,v,inc _ _ iu,inc _ _ jv,r⟩
  | _+8 =>
    obtain ⟨u,iu,r⟩ := a
    exact ⟨u,inc _ _ iu,r⟩

theorem node.weaken {C R : M → M → Prop} (a : node z t C e f)
    (inc : ∀ u v, C u v → R u v) : node z t R e f := by
  obtain ⟨i,j,k,b,s,r⟩ := a
  exact ⟨i,j,k,b,s,r.weaken inc⟩

theorem traced.invert (a : traced z t e f) (s : stamp z k i j e) :
    action t (traced z t) i j f k := by
  obtain ⟨A,ta,ef⟩ := a
  obtain ⟨u,v,l,_,c,r⟩ := ta e f ef
  obtain ⟨rfl,rfl,rfl⟩ := decode s c
  exact r.weaken (fun _ _ x => ⟨A,ta,x⟩)

theorem emptyTable (z : d.ZF) (t : M) : table z t d.z := by
  rintro _ _ ⟨p,pe,_⟩
  exact ((z.empty p).mp pe).elim

theorem mergeTables (a : table z t A) (b : table z t B) :
    ∃ C, table z t C ∧ sub A C ∧ sub B C := by
  obtain ⟨C,c⟩ := (zf842 z).union A B
  have ac : sub A C := fun _ e => (c _).mpr (.inl e)
  have bc : sub B C := fun _ e => (c _).mpr (.inr e)
  refine ⟨C,?_,ac,bc⟩
  rintro i u ⟨p,pc,o⟩
  rcases (c _).mp pc with pa|pb
  · exact (a i u ⟨p,pa,o⟩).weaken (fun _ _ => apSub ac)
  · exact (b i u ⟨p,pb,o⟩).weaken (fun _ _ => apSub bc)

theorem augment (a : table z t A) (b : node z t (ap A) e f) :
    traced z t e f := by
  obtain ⟨p,o⟩ := z.pairSet e f
  obtain ⟨u,eu⟩ := z.pairing p p
  obtain ⟨B,eb⟩ := (zf842 z).union A u
  have ab : sub A B := fun _ h => (eb _).mpr (.inl h)
  refine ⟨B,?_,p,(eb _).mpr (.inr ((eu _).mpr (.inl rfl))),o⟩
  rintro i v ⟨q,qb,op⟩
  apply node.weaken (C := ap A) _ (fun _ _ => apSub ab)
  rcases (eb _).mp qb with qa|qu
  · exact a i v ⟨q,qa,op⟩
  · obtain rfl := ((eu _).mp qu).elim id id
    obtain ⟨rfl,rfl⟩ := opUnique o op
    exact b

end IU846.Machine
