import IU222Payload

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine IU225.PackedProgram
variable {f g : Fn M} {b x : Real M} {P : Real M → Prop}

def Reindex (f : Fn M) (r : Real M) := tape (fun i => bit r (f i))

theorem reindexD {f : Γ → Fn M} {r : Γ → Real M} (d : FnV A f) (a : RV A r) :
    RV A (fun z => Reindex (f z) (r z)) :=
  FnV.tape (t:=fun z i => bit (r z) (f z i))
    (a.bit.up.call (d.up.call (Num.norm (V.last _))))

theorem reindex_bit (d : Inside f) (r : Real M) (i : N M) :
    bit (Reindex f r) i = bit r (f i) := by
  have a : Inside (fun j => bit r (f j)) :=
    graph_exists ((RV.const r).bit.call ((FnV.fixed d).call (Num.norm (V.root M))))
  rw [Reindex,a.bit_tape,bit_bool]

def Injects (f : Fn M) := ∀ i j, f i = f j → i = j

theorem injectsD {f : Γ → Fn M} (a : FnV A f) :
    D A (fun z => Injects (f z)) := by
  apply D.allN; apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact ((a.up.up.call i).eq (a.up.up.call j)).imp (i.eq j)

/-- Pull a paid cover back along an arbitrary internal injection of bit
sites. The payments, lengths, prescribed bits and row labels are unchanged. -/
theorem reindex_ae (d : Inside f) (inj : Injects f) (h : AE M P) :
    AE M (fun r => P (Reindex f r)) := by
  intro k
  obtain ⟨a,l,w,u,t,z,b,s,g⟩ := h k
  obtain ⟨v,y⟩ := seq_exists M (f:=fun i => (f (val M t i)).v)
    (((FnV.fixed d).call (Num.val (V.const _) (Num.norm (V.root _)))).v)
  have q (i) : val M v i = f (val M t i) := by rw [val,y,asN_v]
  refine ⟨a,l,w,u,v,z,b,fun j hj => ⟨(s j hj).1,?_⟩,?_⟩
  · intro i m hi hm e e'
    rw [q,q] at e'
    exact (s _ hj).2 _ _ hi hm e (inj _ _ e')
  intro r _ hr
  let F := fun _ : M.obj => Reindex f (IU222FO.row M r M.empty)
  have Df : RV (base M) F := RV.const _
  obtain ⟨j,hj,p⟩ := g _ (rows_rowsOf Df)
    (by dsimp only; rw [row_rowsOf Df (single_mem.mpr rfl)]; exact hr)
  refine ⟨j,hj,fun m hm => ?_⟩
  have eq := p m hm
  rw [row_rowsOf Df ((s j hj).1 _ hm)] at eq
  unfold F at eq
  rw [reindex_bit d] at eq
  rwa [single_mem.mp ((s j hj).1 _ hm),q]

def Action (f : Fn M) (b r : Real M) := addBits (Reindex f r) b

theorem action_ae (ad : AD M) (d : Inside f) (inj : Injects f) (b : Real M)
    (p : Region M P) (h : AE M P) : AE M (fun r => P (Action f b r)) := by
  apply reindex_ae (P:=fun s => P (addBits s b)) d inj
  apply (raw_law ad (P:=fun s => P (addBits s b))
    (fun a => p (addD a (RV.const _)))).mpr
  exact fun k => translate_thin ((raw_law ad p).mp h k) b

def unpackSite (s : Real M) (i : N M) := minim (fun j => bit s (cp i j) = 1)

theorem unpackSiteD {s : Γ → Real M} (a : RV A s) :
    FnV A (fun t => unpackSite (s t)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  unfold FnV unpackSite
  apply minD
  exact (bitD a.up.up (i.up.cp j)).eq (Num.const _)

theorem index_real (d : Computes (bit x) f) :
    ∃ s, TLe s x ∧ unpackSite s = f := by
  have eq : Tests (bit x) (fun j => ¬f (lo j) = hi j) :=
    (Tests.eq (d.ap Computes.ident.left) Computes.ident.right).not
  let z := fun j => if ¬f (lo j) = hi j then (0 : N M) else 1
  have c : Computes (bit x) z := eq.cong (fun j => by
    unfold z; by_cases h : f (lo j) = hi j <;> simp [h])
  let s := tape z
  have l : TLe s x := by
    apply c.cong
    intro j
    unfold s; rw [c.1.bit_tape]
    unfold z; split <;> simp
  refine ⟨s,l,funext fun i => ?_⟩
  have spec (j) : bit s (cp i j) = 1 ↔ f i = j := by
    unfold s; rw [c.1.bit_tape]; unfold z; rw [lo_cp,hi_cp]
    by_cases t : f i = j <;> simp [t,Ne.symm nz]
  have q := min_spec (P:=fun j => bit s (cp i j) = 1)
    (fun j => (bitD (RV.const _) ((Num.const _).cp j)).eq (Num.const _))
    ⟨_,(spec _).mpr rfl⟩
  exact ((spec _).mp q.1).symm

theorem all_below (ad : AD M) (x : Real M) {Q : Real M → Real M → Prop}
    (q : BinaryD M Q) (a : ∀ s, TLe s x → AE M (Q s)) :
    AE M (fun r => ∀ s, TLe s x → Q s r) := by
  have t := IU223FO.cone_all ad (finite_countable (single_fin M M.empty))
    (d:=degree x) ⟨x,rfl⟩ (fun s r => Q s (IU222FO.row M r M.empty))
    (fun g => q (RV.view ((V.const g).rd (V.root M).up))
      (RV.view ((V.last _).rd (V.const _)))) (by
      rintro s ⟨y,l,h⟩
      exact a s (h.trans ((degree_eq _ _).mp l).1))
  exact Typical.imp t (fun _ _ h s v => h s ⟨x,rfl,v⟩)

/-- One conull event for all signed reindexings computable from the fixed
base. This includes every internally finite composition, not merely a
list of standard words in the generators. -/
def Orbit (x : Real M) (P : Real M → Prop) (r : Real M) :=
  ∀ f, Computes (bit x) f → Injects f → ∀ b, TLe b x → P (Action f b r)

theorem orbit_ae (ad : AD M) (x : Real M) (p : Region M P) (h : AE M P) :
    AE M (Orbit x P) := by
  let Q := fun s r => Injects (unpackSite s) →
    ∀ b, TLe b x → P (Action (unpackSite s) b r)
  have q : BinaryD M Q := by
    intro Γ A s r u v
    apply D.imp (injectsD (unpackSiteD u))
    apply allR
    let b := RV.view (V.last A)
    exact (D.TLe b (RV.const _)).imp
      (p (addD (reindexD (unpackSiteD u.up) v.up) b))
  have a (s) (_ : TLe s x) : AE M (Q s) := by
    have d : Inside (unpackSite s) := (unpackSiteD (RV.const (A:=base M) s)).internal M.empty
    by_cases y : Injects (unpackSite s)
    · have v := all_below ad x (Q:=fun b r => P (Action (unpackSite s) b r))
        (fun b r => p (addD (reindexD (FnV.fixed d) r) b))
        (fun b _ => action_ae ad d y b p h)
      exact v.imp fun _ t _ => t
    exact ae_all fun _ t => (y t).elim
  apply (all_below ad x q a).imp
  intro r hr f d t b j
  obtain ⟨s,u,e⟩ := index_real d
  subst f
  exact hr s u t _ j

end IU222FO.Decode
