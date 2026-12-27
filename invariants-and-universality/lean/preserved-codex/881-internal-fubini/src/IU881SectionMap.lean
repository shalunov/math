import IU881Expose
/-! A section is a total internal degree map. Its definition uses
graph replacement at one ordinal position, without lifting H. -/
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

def replaceRow (M : Model.{u}) (I v i d : M.obj) :=
  graphOn M I fun j => if j = i then d else read M v j

theorem replaceV (I : M.obj) (a : V A f) (b : V A g) (c : V A h) :
    V A fun z => replaceRow M I (f z) (g z) (h z) := by
  unfold replaceRow; apply vgraph (V.const _); apply V.ite <;> sets881

theorem replace_mem (hv : M.mem v (vectors M I)) (i : M.obj)
    (hd : M.mem t (degrees M)) : M.mem (replaceRow M I v i t) (vectors M I) := by
  apply (mem_vectors _ _).mpr
  apply maps_graph (by apply V.ite <;> sets881)
  intro j hj
  split
  · exact hd
  · exact ((mem_vectors _ _).mp hv).2 j hj

theorem replace_get (v i t : M.obj) (hu : M.mem u I) :
    read M (replaceRow M I v i t) u = if u = i then t else read M v u :=
  rd_graph (g:=fun j => if j = i then t else read M v j) (by apply V.ite <;> sets881) hu

def entry (M : Model.{u}) (a i : M.obj) (y : Real M) :=
  degree (join (parameter M a i) y)

theorem vector_splice (ha : lists M I a) (_hn : M.mem n.v I) (x y : Real M) :
    vector M I a (splice n x y) =
      replaceRow M I (vector M I a x) n.v (entry M a n.v y) := by
  apply maps_ext (vector_maps _ _ _) ((mem_vectors _ _).mp
    (replace_mem (vector_in _ _ _) n.v (in_degrees _)))
  intro j hj
  rw [vector_get _ _ hj,replace_get _ _ _ hj]
  split
  next eq => subst j; rw [asN_v,splice_row]; rfl
  next ne =>
    have e : asN M j ≠ n := by
      intro h
      have u := congrArg N.v h
      rw [norm_index ha hj] at u
      exact ne u
    rw [splice_other e,vector_get _ _ hj]

def sectionMap (M : Model.{u}) (I H v i : M.obj) :=
  graphOn M (degrees M) (fun d => read M H (replaceRow M I v i d))

theorem section_mem (hh : Maps M (vectors M I) (degrees M) H)
    (hv : M.mem v (vectors M I)) (i : M.obj) :
    Maps M (degrees M) (degrees M) (sectionMap M I H v i) :=
  maps_graph ((V.const _).rd (replaceV I (V.const _) (V.const _) (V.root M)))
    (fun _ hd => hh.2 _ (replace_mem hv i hd))

theorem section_read (I H v i : M.obj) (ht : M.mem t (degrees M)) :
    read M (sectionMap M I H v i) t = read M H (replaceRow M I v i t) :=
  rd_graph ((V.const _).rd (replaceV I (V.const _) (V.const _) (V.root M))) ht

def value (M : Model.{u}) (I a H : M.obj) (z : Real M) :=
  read M H (vector M I a z)

def rowOutput (I a H : M.obj) (n : N M) (x y : Real M) :=
  read M (sectionMap M I H (vector M I a x) n.v) (entry M a n.v y)

theorem section_splice (ha : lists M I a) (hn : M.mem n.v I) (H : M.obj) (x y : Real M) :
    rowOutput I a H n x y = value M I a H (splice n x y) := by
  unfold rowOutput value entry
  rw [section_read _ _ _ _ (in_degrees _),vector_splice ha hn]; rfl

theorem joint_row_law (ha : lists M I a) (hn : M.mem n.v I) (H : M.obj)
    (p : M.obj → M.obj → Prop) :
    joint (fun x y => p (entry M a n.v y) (rowOutput I a H n x y)) ↔
    Fair M (fun z => p (read M (vector M I a z) n.v) (value M I a H z)) := by
  rw [← splice_law n]
  apply fair_congr; intro z
  dsimp only
  rw [section_splice ha hn,vector_get _ _ hn,asN_v,splice_row]
  rfl

theorem rowOutputV (I a H : M.obj) (n : N M) (v : RV A r) (w : RV A s) :
    V A fun z => rowOutput I a H n (r z) (s z) := by
  have t := vectorV I a v
  have k := V.degree (joinV (RV.const (parameter M a n.v)) w)
  apply V.rd _ k
  apply vgraph (V.const _)
  exact (V.const _).rd (replaceV I t.up (V.const _) (V.last _))

end IU881.Freeze
