import IU332Graph
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

theorem shrink {k l : N M} {f : M.obj} (p : Emb M (S k).v (S l).v f) :
    ∃ g, Emb M k.v l.v g := by
  have up (x) (hx : M.mem x k.v) := (mem_succ k _).mpr (.inl hx)
  have top := (mem_succ k _).mpr (.inr rfl)
  obtain ⟨g,on,r⟩ := map_exists k.v (M:=M)
    (f:=fun i => if read M f i = l.v then read M f k.v else read M f i) (by adfo)
  refine ⟨g,on,?_,?_⟩
  · intro x y hx hy eq
    rw [r _ hx,r _ hy] at eq
    split at eq
    · rename_i a
      split at eq
      · rename_i b; exact p.2.1 _ _ (up _ hx) (up _ hy) (a.trans b.symm)
      · have e := p.2.1 _ _ top (up _ hy) eq
        subst y; exact (no_self M _ hy).elim
    · split at eq
      · have e := p.2.1 _ _ (up _ hx) top eq
        subst x; exact (no_self M _ hx).elim
      · exact p.2.1 _ _ (up _ hx) (up _ hy) eq
  intro x hx
  rw [r _ hx]
  split
  · rename_i a
    apply ((mem_succ _ _).mp (p.2.2 _ top)).resolve_right
    intro b
    have e := p.2.1 _ _ (up _ hx) top (a.trans b.symm)
    subst x
    exact no_self M _ hx
  · rename_i a
    exact ((mem_succ _ _).mp (p.2.2 _ (up _ hx))).resolve_right a

theorem pigeon (l : N M) : ∀ k : N M, ∀ f, Emb M k.v l.v f → k ≤ l := by
  apply D.ind (r:=fun n => ∀ k : N M, ∀ f, Emb M k.v n.v f → k ≤ n) _ _ _ l
  · unfold Emb; adfo
  · intro k f h
    rcases casesN k with rfl | ⟨m,rfl⟩
    · exact refl _
    · exact (M.empty_spec _ (h.2.2 _ (next m))).elim
  · intro n ih k f h
    rcases casesN k with rfl | ⟨m,rfl⟩
    · exact zle _
    · obtain ⟨g,k⟩ := shrink h
      exact monoS (ih _ g k)

def Size (M : Model.{u}) (P : M.obj → Prop) (n : N M) :=
  ∃ f, On M n.v f ∧ Injects M n.v f ∧
    ∀ x, P x ↔ ∃ i, M.mem i n.v ∧ read M f i = x

theorem size_le {P : M.obj → Prop} {k l : N M} (a : Size M P k) (b : Size M P l) : k ≤ l := by
  obtain ⟨f,_,i,p⟩ := a
  obtain ⟨g,_,j,q⟩ := b
  obtain ⟨u,on,h⟩ := map_exists k.v (M:=M)
    (f:=fun x => pick M.empty fun y => M.mem y l.v ∧ read M g y = read M f x)
    (by apply V.pick (V.const _); adfo)
  have eq (x) (hx : M.mem x k.v) : M.mem (read M u x) l.v ∧
      read M g (read M u x) = read M f x := by
    obtain ⟨y,m,e⟩ := (q _).mp ((p _).mpr ⟨x,hx,rfl⟩)
    rw [h _ hx,pick_spec (y:=y) ⟨m,e⟩ (fun z hz => j z y hz.1 m (hz.2.trans e.symm))]
    exact ⟨m,e⟩
  apply pigeon l k u
  refine ⟨on,?_,fun x hx => (eq x hx).1⟩
  intro x y hx hy e
  apply i x y hx hy
  rw [← (eq x hx).2,← (eq y hy).2,e]

theorem size_unique {P : M.obj → Prop} {k l : N M} (a : Size M P k) (b : Size M P l) :
    k = l := anti (size_le a b) (size_le b a)

/-- The component inside S is the intersection of all relatively edge-closed
sets containing x. This description quantifies only over the model's sets. -/
def Reach (M : Model.{u}) (h S x y : M.obj) :=
  M.mem y S ∧ ∀ A, M.mem x A →
    (∀ u v, M.mem u S → M.mem v S → M.mem u A → Edge M h u v → M.mem v A) → M.mem y A

def bit (M : Model.{u}) (h S : M.obj) (n : N M) :=
  ∃ x, M.mem x S ∧ Size M (Reach M h S x) (S₃ n)
where S₃ (k : N M) := IU823FO.S (IU823FO.S (IU823FO.S (ev k)))

def color (M : Model.{u}) (h F : M.obj) := cut M M.omega fun i => bit M h F (asN M i)

variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → M.obj} {n : Γ → N M}
theorem dReach (p : V A a) (q : V A b) (r : V A c) (s : V A d) :
    D A fun t => Reach M (a t) (b t) (c t) (d t) := by
  unfold Reach; layerfo
theorem dBit (p : V A a) (q : V A b) (r : Num A n) :
    D A fun t => bit M (a t) (b t) (n t) := by
  unfold bit Size bit.S₃ ev
  repeat' first | with_reducible apply dReach | layerstep
theorem vColor (p : V A a) (q : V A b) :
    V A fun t => color M (a t) (b t) := by
  unfold color; apply vCut (V.const _)
  exact dBit p.up q.up (Num.norm (V.last _))

theorem color_spec (h F i : M.obj) :
    M.mem i (color M h F) ↔ M.mem i M.omega ∧ bit M h F (asN M i) :=
  mem_cut _ (dBit (V.const _) (V.const _) (Num.norm (V.root M))) _
theorem color_real (h F : M.obj) : M.mem (color M h F) (Cantor M) :=
  (M.power_spec _ _).mpr fun i p => ((color_spec _ _ i).mp p).1

end IU332AD
