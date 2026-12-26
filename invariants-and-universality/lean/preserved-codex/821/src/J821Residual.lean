import J821Piece
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def Residual (M : Model.{u}) (G : M.obj) (a : Real M) := ∀ i, Env M G i a
def Trunc (U : Real M) (k m : N M) := ∃ E : Real M, Bound E k ∧
  ∀ a, OpenAt U 0 a → stage U 0 m a ∨ OpenAt E k a
variable {G R : M.obj} {U W : Real M} {b : N M}

theorem residualR (M : Model.{u}) (G : M.obj) : Region M (Residual M G) := by
  intro Γ A i t
  apply D.allN
  exact envD _ (Num.norm (V.last _)) t.up
theorem truncD (t : RV A x) (c : Num A i) (l : Num A j) :
    D A (fun u => Trunc (x u) (i u) (j u)) := by
  apply D.exR
  let e := RV.view (V.last A)
  apply D.and (boundD e c.up)
  apply allR
  let a := RV.view (V.last A.up)
  exact (openD t.up.up (Num.const _) a).imp
    ((stageD t.up.up (Num.const _) l.up.up a).or (openD e.up c.up.up a))

theorem closed_inside (ad : AD M) (p : ¬ Thin (Residual M G) b) :
    ∃ B : Real M, Large B (S b) ∧ ∀ x, ¬OpenAt B 0 x → Residual M G x := by
  let E := fun i => entry M G i
  let T := fun i => Trunc (E i) (plus (S b) (S i))
  let m := fun i => minim (T i)
  have d : SeqDef M T := fun i j =>
    truncD (entryD (V.const _) i) ((Num.const _).add i.s) j
  have r : Inside m := graph_exists (minD (P:=fun x => T (asN M x))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have tr (i) : T i (m i) := (min_spec (SeqDef.row d i) (truncate_open _ _)).1
  let F := fun i => stage (E i) 0 (m i)
  have fd' : ChoiceDef M F := fun i x =>
    stageD (entryD (V.const _) i) (Num.const _) ((FnV.fixed r).call i) x
  have f : Region M (fun x => ∃ i, ¬F i x) := by
    intro Γ A x v; apply D.exN
    exact (fd' (Num.norm (V.last _)) v.up).neg
  have o : Overt (fun x => ∃ i, ¬F i x) := by
    rintro x ⟨i,h⟩
    exact ⟨m i,fun _ e => ⟨i,(stageL _ _ _).neg _ _ e h⟩⟩
  obtain ⟨B,u⟩ := solo_open f o
  have t : Thin (fun x => ∃ i, Env M G i x ∧ ¬F i x) (S b) := by
    apply thin_sum (F:=fun i x => Env M G i x ∧ ¬F i x) ad
      (fun i x => (envD G i x).and (fd' i x).neg)
    intro i
    obtain ⟨C,c,v⟩ := tr i
    exact ⟨C,c,fun _ ⟨h,q⟩ => (v _ h).resolve_left q⟩
  refine ⟨B,(large_iff _ _).mpr ?_,fun x l i => stage_open _
    (B:=E i) (j:=0) (n:=m i) (not_not.mp (fun q => l ((u _).mpr ⟨i,q⟩)))⟩
  intro h
  apply p
  apply (h.either t).sub
  intro x g
  by_cases w : OpenAt B 0 x
  · obtain ⟨i,v⟩ := (u _).mp w
    exact .inr ⟨i,g i,v⟩
  exact .inl w

theorem merge (u : Works R U) (w : Works R W) (dis : ∀ a, ¬OpenAt W 0 a → OpenAt U 0 a)
    {H : Real M} (e : ∀ a, OpenAt H 0 a ↔ OpenAt U 0 a ∧ OpenAt W 0 a) :
    Works R H := by
  obtain ⟨C,c⟩ := u
  obtain ⟨D,d⟩ := w
  let F := fun i a => (OpenAt C i a ∧ OpenAt W 0 a) ∨ (OpenAt D i a ∧ OpenAt U 0 a)
  have t : ChoiceDef M F := fun i v =>
    ((openD (RV.const _) i v).and (openR _ _ v)).or
      ((openD (RV.const _) i v).and (openR _ _ v))
  obtain ⟨B,r⟩ := open_code t (fun _ =>
    ((openO _ _).both (openO _ _)).either ((openO _ _).both (openO _ _)))
  refine ⟨B,fun a h => ?_⟩
  by_cases p : OpenAt W 0 a
  · have v : ¬OpenAt U 0 a := fun g => h ((e _).mpr ⟨g,p⟩)
    obtain ⟨y,j,l⟩ := c _ v
    exact ⟨y,j,fun i => by rw [l,r]; simp [F,p,v]⟩
  obtain ⟨y,j,l⟩ := d _ p
  exact ⟨y,j,fun i => by rw [l,r]; simp [F,p,dis a p]⟩

theorem best_pieces (ad : AD M) (R : M.obj) :
    ∃ G : M.obj, ∀ i, Optimal (Works (M:=M) R) i (entry M G i) := by
  obtain ⟨U,t⟩ := all_open M
  exact optimize (r:=id) (F:=fun _ => Works R) ad (fun _ x => worksR R x)
    (graph_exists (Num.norm (V.root _))) (fun _ => ⟨U,U,fun _ h => (h (t _)).elim⟩)

theorem thin_residual (ad : AD M) (total : Total M R)
    (g : ∀ i, Optimal (Works R) i (entry M G i)) (b : N M) : Thin (Residual M G) b := by
  apply Classical.byContradiction; intro h
  obtain ⟨B,t,r⟩ := closed_inside ad h
  obtain ⟨L,l,w,z⟩ := positive_piece ad total t
  let i := S (exponent (S b) 0)
  let U := entry M G i
  obtain ⟨H,v,e⟩ := shrink U 0 0 (openR L 0) (openO _ _)
  have s : ∀ a, ¬OpenAt L 0 a → OpenAt U 0 a := fun a u => r a (z a u) i
  apply (large_iff _ _).mp l
  exact (approximate_thin (g i) (merge (g i).1 w s e) v).sub fun a u =>
    ⟨s a u,fun j => u ((e _).mp j).2⟩
end IU821FO
