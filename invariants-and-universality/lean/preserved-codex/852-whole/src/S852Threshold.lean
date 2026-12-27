import S852Brackets
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

def stop (M : Model.{u}) (X : M.obj) (n : N M) (r : Real M) :=
  IU851.Below M X (S (num r n)) (pow n)
def low (M : Model.{u}) (X : M.obj) (r : Real M) := ∃ n, stop M X n r
def cut (M : Model.{u}) (X : M.obj) (r : Real M) := X = M.one ∨ low M X r
theorem stopD (t : V A f) (u : Num A i) (v : RV A x) :
    D A (fun a => stop M (f a) (i a) (x a)) :=
  blD t (numD v u).s (stretchD (Num.const 1) u)
theorem lowD (t : V A f) (v : RV A x) : D A (fun a => low M (f a) (x a)) := by
  apply D.exN; exact stopD t.up (Num.norm (V.last _)) v.up
theorem cutD (t : V A f) (v : RV A x) : D A (fun a => cut M (f a) (x a)) :=
  (t.eq (V.const _)).or (lowD t v)
theorem stopR (M : Model.{u}) (X : M.obj) (n : N M) : Region M (stop M X n) :=
  fun v => stopD (V.const _) (Num.const _) v
theorem lowR (M : Model.{u}) (X : M.obj) : Region M (low M X) :=
  fun v => lowD (V.const _) v
theorem cutR (M : Model.{u}) (X : M.obj) : Region M (cut M X) :=
  fun v => cutD (V.const _) v
theorem stopB (M : Model.{u}) (X : M.obj) (n : N M) : BSet (stop M X n) := by
  apply local_measurable (stopR M X n) (n:=n)
  intro a b v h; unfold stop at *; rwa [←(num_eq _).mpr v]
theorem lowB (M : Model.{u}) (X : M.obj) : BSet (low M X) :=
  measurable_union (F:=stop M X) (fun i t => stopD (V.const _) i t) (stopB M X)
    (lowR M X) (fun _ => Iff.rfl)

theorem later (v : UnitValue M X) (r : Real M) (t : stop M X n r) :
    stop M X (S n) r := by
  apply weak v t (pNZ _)
  rw [powS,show ev (pow n) = pow n ⊞ pow n from rfl,mulP,←Pmul]
  apply mulLe
  change S (num r (S n)) ≤ ev (S (num r n))
  rw [evS]; exact monoS (bounds _ _).2

theorem persists (v : UnitValue M X) (r : Real M) (t : stop M X n r)
    (l : n ≤ m) : stop M X m r := by
  obtain ⟨j,rfl⟩ := apart l
  apply D.ind (r:=fun i => stop M X (n ⊞ i) r) _ _ _ j
  · exact stopD (V.const _) ((Num.const _).add (Num.norm (V.root M))) (RV.const _)
  · rwa [p0]
  intro i h; rw [ps]; exact later v _ h

theorem stopped_cut (law : Fair M coin) (v : UnitValue M X) (n : N M)
    (b0 : b ≠ 0) (t : IU851.Below M (read M coin (event (stop M X n))) a b) :
    IU851.Below M X a b := by
  obtain ⟨k,l,u,g⟩ := grid v (pNZ n)
  have s : ∀ r, stop M X n r → num r n < pred k := by
    intro r h
    have m := mulDrop (u _ _ (pNZ _) h)
    rcases casesN k with rfl|⟨j,rfl⟩
    · exact (lt0 _ m).elim
    rw [pred_s]; exact ss.mp m
  have pl : pred k ≤ pow n := by
    rcases casesN k with rfl|⟨j,rfl⟩
    · rw [pred0]; exact zle _
    rw [pred_s]; exact le_of_lt (Sle.mp l)
  have p := lower_mono law.1 (stopR M X n) (segR n (pred k))
    (stopB M X n) (segB _ _) s t
  have q := seg_upper law pl _ _ b0 p
  rcases casesN k with rfl|⟨j,rfl⟩
  · rw [pred0,zmul] at q; exact (lt0 _ q).elim
  rw [pred_s] at q
  exact down v (g j (next _)) b0 q

theorem low_mass (law : Fair M coin) (v : UnitValue M X) :
    read M coin (event (low M X)) = X := by
  have d : ChoiceDef M (stop M X) := fun u r => stopD (V.const _) u r
  obtain ⟨s,h,e⟩ := event_seq d
  have inc : IU851.Increasing M s := by
    intro i j l z; rw [e,e,mem_event (stopR _ _ _),mem_event (stopR _ _ _)]
    exact fun t => ⟨t.1,persists v _ t.2 l⟩
  have seq : IU851.Seq M (IU851.Borel M) s :=
    ⟨h,fun i => by rw [e]; exact stopB _ _ _⟩
  apply exact_cut (law.1.values _ (lowB _ _)) v
  intro a b b0
  rw [law.1.cont _ _ seq inc (unites d e (lowR M X) (fun _ => Iff.rfl)) a b b0]
  constructor
  · rintro ⟨n,t⟩; rw [e] at t; exact stopped_cut law v n b0 t
  intro t
  obtain ⟨n,k,l,u⟩ := between v t
  refine ⟨n,?_⟩; rw [e]
  apply lower_mono law.1 (segR n k) (stopR M X n) (segB _ _) (stopB _ _ _) _
    (seg_lower law (le_of_lt (below_lt v u)) b0 l)
  exact fun r w => weak v u (pNZ n) (mulLe (Sle.mpr w) _)

theorem full_cut (M : Model.{u}) : event (cut M M.one) = C M :=
  M.ext _ _ fun z => (mem_event (cutR M M.one) z).trans (and_iff_left (.inl rfl))
theorem cut_mass (law : Fair M coin) (v : UnitValue M X) :
    BSet (cut M X) ∧ read M coin (event (cut M X)) = X := by
  by_cases e : X = M.one
  · subst X; unfold BSet; rw [full_cut]; exact ⟨IU851.borel_space M,law.1.one⟩
  have q : cut M X = low M X := funext fun _ => propext (or_iff_right e)
  rw [q]; exact ⟨lowB M X,low_mass law v⟩

theorem end_null (law : Fair M coin) :
    let E := IU851.compl M (C M) (event (low M M.one))
    IU851.Borel M E ∧ read M coin E = M.empty ∧
      ∀ r : Real M, M.mem r.v E ↔ ∀ n, S (num r n) = pow n := by
  have b := lowB M M.one
  have z := IU851.split_add law.1 b (IU851.borel_space M) b.1
  rw [low_mass law (.inr (.inl rfl)),law.1.one] at z
  have p : UnitValue M M.one := .inr (.inl rfl)
  refine ⟨IU851.borel_complement b,cancel_right p
    (law.1.values _ (IU851.borel_complement b)) (.inl rfl) z (.inr (.inl ⟨rfl,rfl⟩)),?_⟩
  intro r; rw [mem_compl,mem_real (lowR _ _),and_iff_right
    (show M.mem r.v (C M) from (M.power_spec _ _).mpr r.sub)]
  exact ⟨fun h i => anti (Sle.mpr (num_lt r i))
    ((total _ _).resolve_right (fun t => h ⟨i,.inl ⟨rfl,t⟩⟩)),
    fun h ⟨i,t⟩ => ir _ ((h i) ▸ below_lt p t)⟩
end IU852FO.Sampler
