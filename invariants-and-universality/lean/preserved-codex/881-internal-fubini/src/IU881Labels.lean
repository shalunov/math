import IU881Base
/-! The selected labels simultaneously give open bit and opposite-bit
tests and flag the exceptional base-computing inputs. -/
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

open IU821FO
variable {p x c U C : Real M}

def label (p : Real M) (K : M.obj) (x c : Real M) :=
  (bit c (cp 0 0) = 1 ↔ below M (degree p) (obs K p x)) ∧
  ∃ y : Real M, obs K p x = degree y ∧
    ∀ i j, bit c (cp (S i) j) = 1 ↔ bit y i = j

theorem labelD (p : Real M) (K : M.obj) (u : RV A r) (v : RV A s) :
    D A (fun t => label p K (r t) (s t)) := by
  have a := obsV K (RV.const p) u
  apply D.and (((bitV v (Num.const _)).eq (Num.const _)).iff (belowD (V.const _) a))
  apply D.exR
  have y := RV.view (V.last A)
  apply D.and (a.up.eq (V.degree y))
  apply D.allN; apply D.allN
  have i := (Num.norm (V.last A.up)).up
  have j := Num.norm (V.last A.up.up)
  exact ((bitV v.up.up.up (i.s.cp j)).eq (Num.const 1)).iff ((bitV y.up.up i).eq j)

def labelGraph (p : Real M) (K : M.obj) :=
  cut M (twoTapes M) fun z => label p K (view M (first M z)) (view M (second M z))

theorem label_iff (p : Real M) (K : M.obj) (x c : Real M) :
    Rel (labelGraph p K) x c ↔ label p K x c := by
  unfold Rel labelGraph
  rw [mem_cut _ (labelD p K (RV.view (firstV (V.root _))) (RV.view (secondV (V.root _)))),
    fst_pair,snd_pair,view_eq,view_eq,and_iff_right (show M.mem (M.ordered x.v c.v)
      (twoTapes M) from in_cross ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr c.sub))]

theorem label_total (p : Real M) (h : Maps M (degrees M) (degrees M) H) :
    Total M (labelGraph p H) := by
  intro x
  obtain ⟨y,d⟩ := (mem_degrees _).mp (h.2 _ (in_degrees (join p x)))
  let q := fun (i j : N M) => (i = 0 ∧ below M (degree p) (obs H p x)) ∨
    (i ≠ 0 ∧ bit y (pred i) = j)
  have n := Num.norm (V.root M)
  obtain ⟨C,a⟩ := mark_set q (((n.lo.eq (Num.const _)).and
    (belowD (V.const _) (V.const _))).or ((n.lo.eq (Num.const _)).neg.and
      ((bitV (RV.const y) n.lo.pred).eq n.hi)))
  refine ⟨C,(label_iff p H x C).mpr ⟨?_,y,d,fun i j => ?_⟩⟩
  · rw [← is_bit]
    exact (a 0 0).trans (by simp [q])
  · rw [← is_bit]
    exact (a _ _).trans (by simp [q,sn])

def live (M : Model.{u}) (G B : M.obj) (n : N M) (x : Real M) :=
  ¬ Env M G n x ∧ ¬ OpenAt (IU821FO.entry M B n) (cp 0 0) x

def showsName (C x y : Real M) :=
  ∀ i j, OpenAt C (cp (S i) j) x ↔ bit y i = j

theorem labeled_pieces (ad : AD M) (a : Maps M (degrees M) (degrees M) H)
    (e : forgets H p) :
    ∃ G B, (Fair M fun x => ∃ n, live M G B n x) ∧
    ∀ n x, live M G B n x → ∃ y : Real M,
      obs H p x = degree y ∧ ¬ TLe p y ∧ showsName (IU821FO.entry M B n) x y := by
  obtain ⟨G,g⟩ := best_pieces ad (labelGraph p H)
  obtain ⟨B,r⟩ := real_choice ad
    (P:=fun n => Piece (labelGraph p H) (IU821FO.entry M G n))
    (fun n c => pieceD (V.const _) (entryD (V.const _) n) c) (fun n => (g n).1)
  have res := thin_to_fair (thin_residual ad (label_total p a) g)
  refine ⟨G,B,?_,fun n x t => ?_⟩
  · apply (res.inter e).mono; intro x h
    obtain ⟨n,t⟩ := Classical.not_forall.mp h.1
    obtain ⟨c,u,v⟩ := r n x t
    exact ⟨n,t,fun b => h.2 (((label_iff p H x c).mp u).1.mp ((v _).mpr b))⟩
  obtain ⟨c,u,v⟩ := r n x t.1
  obtain ⟨q,y,d,w⟩ := (label_iff p H x c).mp u
  refine ⟨y,d,fun h => t.2 ((v _).mp (q.mpr ?_)),fun i j => (v _).symm.trans (w i j)⟩
  rw [d]; exact (below_deg _ _).mpr h

end IU881.Freeze
