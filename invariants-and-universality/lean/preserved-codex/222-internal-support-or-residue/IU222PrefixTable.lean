import IU222StableCore

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

variable {P : Real M → Prop} {Y : Real M → Real M} {J : Real M → N M}

def Lookup (t : N M) (y : Real M) := look (hi t) (Cyl y (lo t))

theorem lookupD {t : Γ → N M} {y : Γ → Real M} (a : Num A t) (b : RV A y) :
    Num A (fun u => Lookup (t u) (y u)) :=
  a.hi.look (cylD b a.lo)

/-- A single actual finite instruction table. The entries only use
the indicated prefix of the received signal. -/
theorem prefix_table (ad : AD M) (p : Region M P) (f : SignalD M Y)
    (g : IndexD M J) (determined : ∀ r s, P r → P s → Y r = Y s → J r = J s)
    (k : N M) :
    ∃ t : N M, Thin (fun r => P r ∧ ¬Lookup t (Y r) = J r) k := by
  obtain ⟨W,h,u,v,w⟩ := stable_core ad p f g (S k)
  have no (r) : ¬∀ n, Conflict W Y J n r := by
    intro bad
    obtain ⟨s,q,a,b⟩ := conflict_limit f g v w bad
    exact b (determined _ _ (u r (bad 0).1) (u s q) a)
  obtain ⟨l,e⟩ := shrink_to_empty ad (conflictD W f g) (conflict_down W Y J) no (S k)
  let B := fun i j => ∃ s, ¬OpenAt W 0 s ∧ Cyl (Y s) l = i ∧ J s = j
  have b : SeqDef M B := by
    intro Γ A i j a d
    apply D.exR
    let s := RV.view (V.last A)
    exact (openR _ _ s).neg.and
      (((cylD (f s) (Num.const _)).eq a.up).and ((g s).eq d.up))
  let L := fun i => minim (B i)
  have lin : Inside L :=
    graph_exists (minD (P:=fun a => B (asN M a))
      (b (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨m,hb⟩ := (level_count l).bounded
  refine ⟨cp l (tab m L),(h.either e).sub ?_⟩
  rintro r ⟨q,t⟩
  by_cases a : OpenAt W 0 r
  · exact .inl ⟨q,a⟩
  have c := min_spec (b.row (Cyl (Y r) l)) ⟨J r,r,a,rfl,rfl⟩
  obtain ⟨s,j,eq,z⟩ := c.1
  refine .inr ⟨a,s,j,cyl_agree eq.symm,fun y => t ?_⟩
  rw [Lookup,lo_cp,hi_cp,look_tab lin (hb _ ⟨Y r,rfl⟩)]
  exact z.symm.trans y.symm

/-- For the converse choose the least sufficiently accurate table at each precision.
Arbitrarily accurate tables produce a single conull domain of exact
functional dependence. -/
theorem readback_core (ad : AD M) (p : Region M P) (f : SignalD M Y)
    (g : IndexD M J)
    (tables : ∀ k, ∃ t : N M, Thin (fun r => P r ∧ ¬Lookup t (Y r) = J r) k) :
    ∃ E : Real M, Small E ∧ ∀ r s, P r → P s → ¬AllOpen E r → ¬AllOpen E s →
      Y r = Y s → J r = J s := by
  let Q := fun k t => Thin (fun r => P r ∧ ¬Lookup t (Y r) = J r) k
  have d : SeqDef M Q := by
    intro Γ A k t a b
    let r := RV.view (V.last A.up)
    exact thinD a ((p r).and ((lookupD b.up.up (f r)).eq (g r)).neg)
  let t := fun k => minim (Q k)
  have h : Inside t := graph_exists (minD (P:=fun a => Q (asN M a))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  let F := fun k r => P r ∧ ¬Lookup (t k) (Y r) = J r
  have fd : ChoiceDef M F := fun k r =>
    (p r).and ((lookupD ((FnV.fixed h).call k) (f r)).eq (g r)).neg
  let R := fun r => ∃ n, ∀ k, n ≤ k → ¬F k r
  have rd : Region M R := by
    intro Γ A r a
    apply D.exN; apply D.allN
    let k := Num.norm (V.last A.up)
    exact ((Num.norm (V.last A)).up.le k).imp (fd k a.up.up).neg
  have ok (b) : Thin (fun r => ¬R r) b := by
    have y : Thin (fun r => ∃ i, F (plus b (S i)) r) b :=
      thin_sum (F:=fun i => F (plus b (S i))) ad
        (fun i r => fd ((Num.const _).add i.s) r)
        (fun i => (min_spec (d.row _) (tables _)).1)
    apply y.sub
    intro r a
    apply byContradiction
    intro no
    apply a
    refine ⟨S b,fun k l v => ?_⟩
    obtain ⟨i,e⟩ := IU821FO.apart l
    rw [e,sp,← ps] at v
    exact no ⟨i,v⟩
  obtain ⟨E,e,a⟩ := conull_of_thin ad rd ok
  refine ⟨E,e,?_⟩
  intro r s hr hs u v eq
  obtain ⟨i,l⟩ := a _ u
  obtain ⟨j,m⟩ := a _ v
  have b : Lookup (t (plus i j)) (Y r) = J r :=
    not_not.mp fun q => l _ (leP _ _) ⟨hr,q⟩
  have c : Lookup (t (plus i j)) (Y s) = J s :=
    not_not.mp fun q => m _ (leQ _ _) ⟨hs,q⟩
  rw [eq] at b
  exact b.symm.trans c

end IU222FO.Decode
