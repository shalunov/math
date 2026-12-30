import RR.ModelStatement

/-! Oracle codes in the model. A single total numerical program emits
all the cylinders at all levels. The silent output is zero. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3100000
set_option maxRecDepth 5000

variable {U y : Real M} {A : N M → Real M → Prop} {d : Fn M}
  {P : N M → N M → Prop} {Q : N M → Real M → Prop}

def Stream (y U : Real M) : Prop := ∃ h, Computes (bit y) h ∧ Enumerates h U

theorem Stream.machine (h : Stream y U) :
    ∃ e, ∀ j r, OpenAt U j r ↔ ∃ n, Oracle.Seen y e j n r := by
  obtain ⟨f,a,b⟩ := h
  obtain ⟨e,z⟩ := Finite.compile a
  refine ⟨cp 0 e,fun j r => ?_⟩
  rw [← Oracle.seen_iff]
  constructor
  · rintro ⟨w,m,t⟩
    obtain ⟨s,q,rfl⟩ := (Oracle.cert_emits z b _ _).mp m
    exact ⟨s,q,t⟩
  rintro ⟨s,q,t⟩
  exact ⟨_,(Oracle.cert_emits z b _ _).mpr ⟨s,q,rfl⟩,t⟩

/-- Uniform emission of an internally indexed family of clopen windows.
A trigger may have arbitrarily many witnesses. -/
theorem emit (u : Computes (bit y) d) (a : ∀ i, Local (d i) (A i))
    (p : Check (bit y) (fun z => A (lo z) (sample (hi z))))
    {H : N M → N M → N M → Prop}
    (h : Check (bit y) (fun z => H (lo z) (lo (hi z)) (hi (hi z))))
    (e : ∀ j i, P j i ↔ ∃ s, H j i s) :
    ∃ V, Stream y V ∧ ∀ j x, OpenAt V j x ↔ ∃ i, P j i ∧ A i x := by
  let i := fun z : N M => lo (hi z)
  let s := fun z : N M => lo (hi (hi z))
  let w := fun z : N M => hi (hi (hi z))
  let gate := fun z : N M => H (lo z) (i z) (s z) ∧
    lo (w z) = d (i z) ∧ A (i z) (sample (w z))
  have r : Check (bit y) gate := by
    have v := h.pre (ident.left.pair (ident.right.left.pair ident.right.right.left))
    have g := p.pre (ident.right.left.pair ident.right.right.right)
    have t := Check.eq ident.right.right.right.left (u.ap ident.right.left)
    simpa only [gate,i,s,w,lo_cp,hi_cp] using v.both (t.both g)
  let f := fun z => @ite _ (gate z) (Classical.propDecidable _) (cp 1 (w z)) 0
  have c : Computes (bit y) f := r.choose ((kon 1).pair ident.right.right.right) (kon 0)
  obtain ⟨V,b⟩ := represents c.1
  refine ⟨V,⟨_,c,b⟩,fun j x => ?_⟩
  constructor
  · rintro ⟨v,l,t⟩
    obtain ⟨z,g⟩ := (b j v).mp l
    unfold f at g
    split at g
    next ok =>
      obtain rfl := (cp_inj g).2
      obtain ⟨hz,hw,ha⟩ := ok
      rw [lo_cp] at hz
      refine ⟨_,(e j _).mpr ⟨_,hz⟩,a _ _ _ ?_ ha⟩
      rw [← hw]
      exact (sample_mem _).same t
    have h1 := congrArg lo g
    rw [lo_zero,lo_cp] at h1
    exact (nz h1.symm).elim
  rintro ⟨k,l,t⟩
  obtain ⟨n,z⟩ := (e j k).mp l
  refine ⟨Cyl x (d k),(b j (Cyl x (d k))).mpr ⟨cp k (cp n (Cyl x (d k))),?_⟩,own x (d k)⟩
  have v := a k _ _ (agreeCyl (sample_mem (Cyl x (d k)))) t
  simp only [f,gate,i,s,w,lo_cp,hi_cp,z,show lo (Cyl x (d k)) = d k by rw [Cyl,lo_tab],
    v,and_self,ite_true]

theorem emit_decidable (u : Computes (bit y) d) (a : ∀ i, Local (d i) (A i))
    (p : Check (bit y) (fun z => A (lo z) (sample (hi z))))
    (h : Check (bit y) (fun z => P (lo z) (hi z))) :
    ∃ V, Stream y V ∧ ∀ j x, OpenAt V j x ↔ ∃ i, P j i ∧ A i x := by
  apply emit u a p (H:=fun j i _ => P j i)
  · simpa only [lo_cp,hi_cp] using h.pre (ident.left.pair ident.right.left)
  exact fun j i => ⟨fun r => ⟨0,r⟩,fun ⟨_,r⟩ => r⟩

/-- Exact finite-stage mass at the common depth n. -/
def cells (x : Real M) (e j n : N M) (A : Real M → Prop) :=
  fun r => Oracle.Seen x e j n r ∧ A r

theorem cellsPC {j n : Fn M} (f : Computes (bit y) j) (t : Computes (bit y) n)
    (a : ∀ i, Local (n i) (A i))
    (p : Check (bit y) (fun z => A (lo z) (sample (hi z)))) (e : N M) :
    Computes (bit y) (fun i => size (cells y e (j i) (n i) (A i)) (n i)) := by
  apply countLevelPC (T:=fun i => slice (cells y e (j i) (n i) (A i)) (n i)) _ t
    (fun _ _ ⟨r,h,_⟩ => ⟨r,h⟩)
  have s := Oracle.seenPC (kon e) (f.ap ident.left) (t.ap ident.left) ident.right
  apply ((levelPC (t.ap ident.left) ident.right).both (s.both p)).congr
  intro i
  apply Iff.symm
  apply slice_iff
  exact fun _ _ h z => ⟨Oracle.seenL _ _ _ _ _ _ h z.1,a _ _ _ h z.2⟩

end FirstJump.Transfer.Internal
