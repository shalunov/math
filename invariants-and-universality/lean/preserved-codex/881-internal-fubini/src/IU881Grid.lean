import IU881Heavy
/-! Finite Markov bound with one common threshold k. Every heavy
first word pays for an entire copy of the m-level in its fibre. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


theorem bind (s : M.sub X (words n)) (O : M.obj) (k m : N M)
    (h : ∀ x, M.mem x X → heavy O x k m) :
    ∃ G, ∀ x, M.mem x X → inj M (words m) (vertical O x (plus k m)) (read M G x) := by
  apply word_ind n (p:=fun U => ∃ G, ∀ x, M.mem x U →
    inj M (words m) (vertical O x (plus k m)) (read M G x)) X s
  · intro Γ A g v; repeat' first | with_reducible apply injD |
      with_reducible apply vertV | fs881
  · exact ⟨M.empty,fun _ u => (M.empty_spec _ u).elim⟩
  · rintro W w _ hw out ⟨G,e⟩
    obtain ⟨f,v⟩ := h _ hw
    obtain ⟨g,t,q⟩ := extend_graph M W w G f
    refine ⟨g,fun x hx => ?_⟩
    rcases tag_mem.mp hx with a|rfl
    · rw [q _ a (fun u => out (u ▸ a))]
      exact e _ a
    · rwa [t]

def level (O : M.obj) (n : N M) :=
  cut M (words n) fun w => seen M O w n

theorem level_mem (O w : M.obj) (n : N M) :
    M.mem w (level O n) ↔ seen M O w n := by
  unfold level
  rw [mem_cut _ (seenD (V.const _) (V.root _) (Num.const _)),in_words]
  exact ⟨And.right,fun t => ⟨t.1,t⟩⟩

theorem grid_bound (b : budget M O (ev k))
    (s : M.sub X (words (plus k m))) (h : ∀ x, M.mem x X → heavy O x k m) :
    fits M X (words m) := by
  rcases compare _ _ (words m) s with v|⟨f,hf,x,hx,skipped⟩
  · exact v
  obtain ⟨G,g⟩ := bind s O k m h
  obtain ⟨L,v,u⟩ := b (ev m)
  rw [← ev_add] at v u
  let n := plus k m
  let front := fun w => read M f (half m w ev)
  let back := fun w => read M (read M G (front w)) (half m w (fun i => S (ev i)))
  let encode := fun w => read M L (weave n (front w) (back w))
  have dv : V (base M) front := (V.const f).rd (halfV (Num.const _) (V.root _) (ev_in M))
  have de : V (base M) encode := (V.const L).rd (weaveV (Num.const n) dv
    (((V.const G).rd dv).rd (halfV (Num.const _) (V.root _) (odd_in M))))
  have a (w) : M.mem (front w) X := hf.1 _ (half_sub m w (ev_in M))
  have c (w) : M.sub (front w) n.v := (in_words _ _).mp (s _ (a w))
  have t (w) : M.sub (back w) n.v ∧ seen M O (weave n (front w) (back w)) (ev n) :=
    (vert_mem _ _ _ _).mp ((g _ (a w)).1 _ (half_sub m w (odd_in M)))
  have one (w z) (hw : M.mem w (words (ev m))) (hz : M.mem z (words (ev m)))
      (e : encode w = encode z) : w = z := by
    obtain ⟨j,l⟩ := weave_inj (c w) (t w).1 (c z) (t z).1 (u _ _ (t w).2 (t z).2 e)
    apply half_inj hw hz (hf.2 _ _ (half_sub _ _ (ev_in M)) (half_sub _ _ (ev_in M)) j)
    unfold back at l
    rw [j] at l
    exact (g _ (a z)).2 _ _ (half_sub _ _ (odd_in M)) (half_sub _ _ (odd_in M)) l
  have enc := inj_graph (words (ev m)) (words (ev m)) de
    (fun w _ => (in_words _ _).mpr (v _ (t w).2)) one
  have emp : M.mem M.empty (words m) :=
    (in_words _ _).mpr (fun _ e => (M.empty_spec _ e).elim)
  obtain ⟨hs,ht⟩ := (vert_mem _ _ _ _).mp ((g x hx).1 _ emp)
  obtain ⟨w,hw,eq⟩ := full _ _ (fun _ a => a) _ enc _
    ((in_words _ _).mpr (v _ ht))
  rw [rd_graph de hw] at eq
  exact (skipped _ (half_sub m w (ev_in M))
    (weave_inj (c w) (t w).1 ((in_words _ _).mp (s _ hx)) hs
      (u _ _ (t w).2 ht eq)).1).elim

end IU881.Freeze
