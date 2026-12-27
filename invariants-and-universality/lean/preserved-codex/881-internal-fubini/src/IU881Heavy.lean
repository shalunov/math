import IU881Weave
/-! Heavy first words are detected when a copy of the entire comparison
level embeds into the accepted second words. -/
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

def vertical (O x : M.obj) (n : N M) :=
  cut M (words n) (fun w => seen M O (weave n x w) (ev n))

theorem vertV (b : V A f) (x : V A g) (d : Num A i) :
    V A fun t => vertical (f t) (g t) (i t) :=
  vcut (vpow d.v) (seenD b.up (weaveV d.up x.up (V.last _)) (d.up.add d.up))

theorem vert_mem (O x w : M.obj) (n : N M) :
    M.mem w (vertical O x n) ↔ M.sub w n.v ∧ seen M O (weave n x w) (ev n) := by
  unfold vertical; rw [mem_cut _ (seenD (V.const _) (weaveV (Num.const _)
    (V.const _) (V.root _)) (Num.const _)),in_words]

theorem seen_carry (s : same m X Y) (u : m ≤ n) (v : M.sub Y n.v)
    (e : seen M O X m) : seen M O Y n := by
  obtain ⟨_,i,h,t⟩ := e
  exact ⟨v,i,ll h u,(s.mono h).carry t⟩

theorem vert_step (a : M.mem w (vertical O X n)) (b : same n w t) (c : M.sub t (S n).v) :
    M.mem t (vertical O X (S n)) := by
  have e := le_of_lt (next n)
  exact (vert_mem _ _ _ _).mpr ⟨c,seen_carry (weave_agree e (fun _ _ => Iff.rfl) b)
    (twice_mono e) (weave_sub _ _ _) ((vert_mem _ _ _ _).mp a).2⟩

def heavy (O x : M.obj) (k m : N M) :=
  fits M (words m) (vertical O x (plus k m))

theorem heavyD (a : V A f) (b : V A g) (d : Num A i) (c : Num A j) :
    D A fun t => heavy (f t) (g t) (i t) (j t) :=
  fitsD (vpow c.v) (vertV a b (d.add c))

theorem heavy_step (h : heavy O X k m) : heavy O X k (S m) := by
  obtain ⟨f,hf⟩ := h
  let n := plus k m
  let u := fun t => read M f (pre m t)
  let g := fun t => if M.mem m.v t then tag M (u t) n.v else u t
  have dg : V (base M) g := by unfold g u tag pre; apply V.ite <;> sets881
  have hv (t) : M.mem (u t) (vertical O X n) :=
    hf.1 _ ((in_words _ _).mpr (pre_ext m t).1)
  have hu (t) : M.sub (u t) n.v := ((vert_mem _ _ _ _).mp (hv t)).1
  unfold heavy; rw [ps]
  refine ⟨_,inj_graph _ _ dg (fun x _ => ?_) (fun x y hx hy e => ?_)⟩
  · unfold g; split
    · refine vert_step (hv x) ?_ (tag_sub (hu x))
      intro i hi
      rw [tag_mem,or_iff_left (show i.v ≠ n.v from fun e => ne_of_lt hi (N.ext e))]
    · exact vert_step (hv _) (fun _ _ => Iff.rfl) (lift_sub (hu _))
  have eq : u x = u y ∧ (M.mem m.v x ↔ M.mem m.v y) := by
    unfold g at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact ⟨tag_inj (hu x) (hu y) e,iff_of_true a b⟩
    · exact (tag_ne (hu y) e).elim
    · exact (tag_ne (hu x) e.symm).elim
    · exact ⟨e,iff_of_false a b⟩
  have s := hf.2 _ _ ((in_words _ _).mpr (pre_ext m x).1)
    ((in_words _ _).mpr (pre_ext m y).1) eq.1
  apply word_eq _ ((in_words _ _).mp hx) ((in_words _ _).mp hy)
  exact same_next (fun i h => by rw [← pre_same m x i h,s,pre_same m y i h]) eq.2

theorem heavy_mono (h : heavy O X k m) (le : m ≤ n) : heavy O X k n := by
  apply D.ind (r:=fun i => m ≤ i → heavy O X k i) _ _ _ n le
  · apply D.imp; · fd
    apply heavyD <;> sets881
  · intro a; rwa [← anti a (zle _)]
  · intro i ih a
    rcases a with e|e
    · rwa [← e]
    exact heavy_step (ih (ltS.mp e))

theorem heavy_same (s : same (plus k m) X Y) (h : heavy O X k m) :
    heavy O Y k m := by
  obtain ⟨f,u,v⟩ := h
  refine ⟨f,⟨fun w hw => ?_,v⟩⟩
  obtain ⟨a,b⟩ := (vert_mem _ _ _ _).mp (u _ hw)
  exact (vert_mem _ _ _ _).mpr ⟨a,seen_carry (weave_agree (refl _) s
    (fun _ _ => Iff.rfl)) (refl _) (weave_sub _ _ _) b⟩
end IU881.Freeze
