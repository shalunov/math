import IU641Compression
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


theorem listD {X T : Γ → M.obj} (hx : V A X) (ht : V A T) :
    D A (fun a => ListOf M (X a) (T a)) := by
  unfold ListOf tag arr
  repeat' first | with_reducible apply cls1V | fo1

theorem recordD {X : Γ → M.obj} {i r d : Γ → N M}
    (hx : V A X) (hi : Num A i) (hr : Num A r) (hd : Num A d) :
    D A (fun a => Record M (X a) (i a) (r a) (d a)) := by
  unfold Record digit arr
  fo

theorem stampD {X q : Γ → M.obj} {r d : Γ → N M}
    (hx : V A X) (hr : Num A r) (hd : Num A d) (hq : V A q) :
    D A (fun a => Stamp M (X a) (r a) (d a) (q a)) := by
  unfold Stamp tag arr
  repeat' first | with_reducible apply recordD | with_reducible apply cls1V | fo1

theorem blockD {X B L : Γ → M.obj} (hx : V A X) (hb : V A B) (hl : V A L) :
    D A (fun a => BlockWord M (X a) (B a) (L a)) := by
  unfold BlockWord Band arr
  repeat' first | with_reducible apply stampD | fo1

theorem encodedD {T x : Γ → M.obj} (ht : V A T) (hx : V A x) :
    D A (fun a => Encoded M (T a) (x a)) := by
  unfold Encoded pulse mark arr
  repeat' first | with_reducible apply listD | with_reducible apply blockD | fo2

def value1 (M : Model.{u}) (G T : M.obj) :=
  pick (cls1 M (constant M M.empty)) fun y =>
    ∃ x, M.mem x (cantor M) ∧ Encoded M T x ∧ y = read M G (cls M x)

theorem value1V (M : Model.{u}) (G : M.obj) : V (base M) (value1 M G) := by
  unfold value1
  apply V.pick (V.const _)
  repeat' first | with_reducible apply encodedD | with_reducible apply clsV | fo1

theorem value1_good {G : M.obj} (h : OntoGraph M G (Q M) (X1 M)) (T : M.obj) :
    M.mem (value1 M G T) (X1 M) := by
  unfold value1
  generalize e : pick _ _ = t
  rcases (pick_iff _ _ _).mp e.symm with ⟨⟨x,hx,_,rfl⟩,_⟩|⟨rfl,_⟩
  · exact (onto_read h).1 _ ((Q_spec M _).mpr ⟨_,hx,rfl⟩)
  · exact (X1_spec M _).mpr ⟨_,constant_over (empty_real M),rfl⟩

theorem value1_eq (G : M.obj) {T x : M.obj} (hx : M.mem x (cantor M)) (e : Encoded M T x) :
    value1 M G T = read M G (cls M x) := by
  apply pick_spec
  · exact ⟨_,hx,e,rfl⟩
  rintro y ⟨z,_,g,rfl⟩
  rw [(cls_eq hx).mpr (payload_unique g e)]

/-- A fixed graph on all unordered triples. It uses the shifted padded
subcode of the compressed words; the default applies off that subcode. -/
theorem compressed_graph (M : Model.{u}) :
    ∃ F, GraphOn M F (triples M (X1 M)) (X1 M) ∧
      ∀ B, M.sub B (X1 M) →
        (∀ x, M.mem x (cantor M) → ∃ T, Three M B T ∧ Encoded M T x) → Colors M (X1 M) F B := by
  obtain ⟨G,_,hg,_,_⟩ := quotient_surjections M
  obtain ⟨F,g,e⟩ := make_graph (X:=triples M (X1 M)) (value1V M G)
    (fun t _ => value1_good hg t)
  refine ⟨F,g,?_⟩
  intro B sb all y hy
  obtain ⟨q,hq,rfl⟩ := (onto_read hg).2 _ hy
  obtain ⟨x,hx,rfl⟩ := (Q_spec _ _).mp hq
  obtain ⟨T,t,h⟩ := all x hx
  exact ⟨_,t,(e _ ((triples_spec M _ _).mpr (t.mono sb))).trans (value1_eq G hx h)⟩

end IU641.FO
