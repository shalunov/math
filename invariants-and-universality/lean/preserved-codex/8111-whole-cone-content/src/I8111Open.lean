import I8111Anchor

/-! Work with open preimages after arbitrary projections. The closed cover then gives complementation without a second limit construction. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T D A₀ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def OpenOn (T : Tree M) (A : M.obj → Prop) :=
  ∀ p, Path T p → A p → ∃ n : N M, ∀ q, Path T q → cut p n = cut q n → A q

theorem open_iff (T : Tree M) (P : M.obj) :
    (chart T).IsOpen ((chart T).test P) ↔ OpenOn T (fun p => M.mem p P) :=
  ⟨fun a p v m => let ⟨n,w⟩ := a ⟨p,v⟩ m; ⟨n,fun q b => w ⟨q,b⟩⟩,
    fun a p m => let ⟨n,w⟩ := a p.val p.2 m; ⟨n,fun q => w q.val q.2⟩⟩

variable {U V : M.obj → Prop}

theorem OpenOn.congr (e : OpenOn T U) (b : ∀ p, Path T p → (U p ↔ V p)) : OpenOn T V := by
  intro p a t
  obtain ⟨n,d⟩ := e p a ((b _ a).mpr t)
  exact ⟨n,fun q v h => (b _ v).mp (d q v h)⟩

theorem OpenOn.pull (e : OpenOn T U) (d : Projection D T G) :
    OpenOn D (fun p => U (project M G p)) := by
  intro p a t
  obtain ⟨n,d'⟩ := e _ (d.path a) t
  exact ⟨n,fun q v h => d' _ (d.path v) (by rw [d.at_cut a,d.at_cut v,h])⟩

theorem OpenOn.inter (e : OpenOn T U) (d : OpenOn T V) : OpenOn T (fun p => U p ∧ V p) := by
  intro p a t
  obtain ⟨m,f⟩ := e _ a t.1
  obtain ⟨n,g⟩ := d _ a t.2
  exact ⟨plus m n,fun _ b j => ⟨f _ b (cut_shorter a b j (leP _ _)),g _ b (cut_shorter a b j (leQ _ _))⟩⟩

def Resoluble (T : Tree M) (U : M.obj → Prop) :=
  ∀ n : N M, ∃ (D : Tree M) (d : Cover D T), Anchored d n ∧
    OpenOn D (fun p => U (project M d.node p))

def Good (T : Tree M) (P : M.obj) :=
  ∀ (D : Tree M) (G : M.obj), Projection D T G → Resoluble D (fun p => M.mem (project M G p) P)

theorem open_good (a : OpenOn T (fun p => M.mem p P)) : Good T P :=
  fun D _ j n => ⟨D,identity D,anchor_id D n,(a.pull j).pull (identity D).projection⟩

theorem Good.congr (a : Good T P) (h : ∀ p, Path T p → (M.mem p P ↔ M.mem p Q)) : Good T Q := by
  intro D G j n
  obtain ⟨R,d,v,w⟩ := a D G j n
  exact ⟨_,d,v,w.congr (fun _ c => h _ (j.path (d.projection.path c)))⟩

theorem Good.determined (a : Good T P) (ac : Brief824.Relative.choice M.toSets) : Determined T P := by
  obtain ⟨R,d,_,w⟩ := a T _ (identity_projection T) 0
  apply covered_open ac d
  rw [open_iff]
  apply w.congr
  intro p v
  dsimp only
  rw [preimage_iff,and_iff_right v,identity_path (d.projection.path v)]

end IU8111DC.TreeGame.Challenge
