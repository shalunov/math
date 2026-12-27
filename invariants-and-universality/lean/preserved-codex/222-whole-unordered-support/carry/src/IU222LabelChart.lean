import IU222LiftedRecords
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {k m n i w : N M} {r s : Real M} {f : Fn M}

def Chart (k : N M) (f : Fn M) := Inside f ∧ IU821FO.Lists (Level k) (pow k) f

theorem chart_exists (n : N M) : ∃ k, n ≤ pow k ∧ ∃ f, Chart k f := by
  have h : n ≤ pow n := by
    apply rising (f:=@pow M) (graph_exists (stretchD (Num.const 1) (Num.norm (V.root M))))
    intro i
    change stretch 1 i < stretch 1 (S i)
    rw [stretch_s]
    simpa only [p0,pow] using strictR (stretch 1 i) (pow_pos i)
  obtain ⟨a,u⟩ := level_count n
  exact ⟨n,h,_,fnVal M a,u⟩

def label (k : N M) (f : Fn M) (r : Real M) := index f (pow k) (Cyl r k)
def residual (k : N M) := Reindex (plus k)
def install (w : N M) (s : Real M) :=
  patch w (Reindex (fun j => IU823FO.cut j (lo w)) s)

theorem labelD (h : Chart k f) {r : Γ → Real M} (a : RV A r) :
    Num A (fun z => label k f (r z)) :=
  (FnV.fixed (index_in h.1 _)).call (cylD a (Num.const _))

theorem residualD (k : N M) : SignalD M (residual k) :=
  fun r => reindexD (FnV.fixed (graph_exists ((Num.const _).add (Num.norm (V.root M))))) r

theorem installD : Signals M (@install M) :=
  by
  intro Γ A w r u v
  exact patchD u (reindexD (f:=fun t j => IU823FO.cut j (lo (w t)))
    ((Num.norm (V.last _)).cut u.up.lo) v)

theorem residual_bit (k i : N M) (r : Real M) :
    bit (residual k r) i = bit r (plus k i) :=
  reindex_bit (graph_exists ((Num.const _).add (Num.norm (V.root M)))) _ _

theorem level_length (a : Level k w) : lo w = k := by
  obtain ⟨r,rfl⟩ := a; exact lo_tab _ _

theorem cut_plus (k i : N M) : IU823FO.cut (plus k i) k = i := by
  apply D.ind (r:=fun j => IU823FO.cut (plus j i) j = i) _ _ _ k
  · let j := Num.norm (V.root M)
    exact ((j.add (Num.const _)).cut j).eq (Num.const _)
  · simp
  intro j h; rw [sp,cutss,h]

theorem install_head (a : Level k w) (s : Real M) : Cyl (install w s) k = w := by
  have t : InCyl (install w s) w := patch_cyl _ _
  obtain ⟨r,rfl⟩ := a
  exact cyl_eq (rev (agreeCyl t))

theorem install_tail (a : Level k w) (s : Real M) : residual k (install w s) = s := by
  apply Real.by_bit
  intro i
  have d : Inside (fun j => IU823FO.cut j k) :=
    graph_exists ((Num.norm (V.root _)).cut (Num.const _))
  rw [residual_bit,install,patch_bit,level_length a,ite_eq_right (nlt (leP _ _)),
    reindex_bit d,cut_plus]

theorem chart_head (h : Chart k f) (r : Real M) :
    label k f r < pow k ∧ f (label k f r) = Cyl r k := h.2.recovers ⟨r,rfl⟩

theorem chart_install (h : Chart k f) (v : i < pow k) (r : Real M) :
    label k f (install (f i) r) = i ∧ residual k (install (f i) r) = r := by
  have l := h.2.has v
  have y := chart_head h (install (f i) r)
  exact ⟨h.2.1 _ _ y.1 v (y.2.trans (install_head l _)),install_tail l _⟩

theorem agree_split (k m : N M) (r s : Real M) : Agree r s (plus k m) ↔
    Cyl r k = Cyl s k ∧ Agree (residual k r) (residual k s) m := by
  refine ⟨fun u => ⟨cyl_eq (u.mono (leP _ _)),fun i l => ?_⟩,?_⟩
  · rw [residual_bit,residual_bit]; exact u _ (strictR _ l)
  rintro ⟨a,b⟩ i l
  rcases split_sum _ _ _ l with t|⟨j,v,rfl⟩
  · exact cyl_agree a i t
  simpa only [residual_bit] using b _ v

theorem agree_chart (h : Chart k f) (m : N M) (r s : Real M) :
    Agree r s (plus k m) ↔ label k f r = label k f s ∧
      Agree (residual k r) (residual k s) m := by
  rw [agree_split]
  exact and_congr ⟨fun t => congrArg (index f (pow k)) t,fun t =>
    (chart_head h r).2.symm.trans ((congrArg f t).trans (chart_head h s).2)⟩ Iff.rfl

theorem chart_round (h : Chart k f) (r : Real M) :
    install (f (label k f r)) (residual k r) = r := by
  apply Real.by_bit
  intro i
  obtain ⟨a,v⟩ := chart_install h (chart_head h r).1 (residual k r)
  exact ((agree_chart h (S i) _ _).mpr ⟨a,by rw [v]; exact fun _ _ => rfl⟩) _
    (tll (next _) (leQ _ _))

end IU222FO.Decode
