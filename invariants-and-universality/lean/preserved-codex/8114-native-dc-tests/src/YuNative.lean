import YuRecurrence

/-! Same-model universal first layer and recurrence. Universal coverage
is over every total oracle graph in the model's least recursion closure.
The interpreter does not require a family of standard programs. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

variable {X U W r : Real M} {p : Fn M} {e : N M}

namespace Oracle
theorem cert_emits (v : Finite.Implements X e p) (u : Enumerates p W)
    (j w : N M) : Mark W j w ↔
      ∃ t, lo (output X (cp 0 e) j t) = 1 ∧ hi (output X (cp 0 e) j t) = w := by
  rw [u]
  constructor
  · rintro ⟨i,d⟩
    obtain ⟨s,a,b⟩ := (v _ _).mpr d
    refine ⟨cp s (cp i w),?_⟩
    simp only [output,certReport,lo_cp,hi_cp,ite_true]
    rw [ite_eq_left (And.intro a b),lo_cp,hi_cp]
    exact ⟨rfl,rfl⟩
  rintro ⟨t,a,b⟩
  simp only [output,certReport,lo_cp,hi_cp,ite_true] at a b
  by_cases h : Finite.Verified X (lo t) ∧
      Finite.Row (lo t) e (cp j (lo (hi t))) (cp 1 (hi (hi t)))
  · rw [ite_eq_left h,hi_cp] at b
    exact ⟨lo (hi t),by rw [← b]; exact (v _ _).mp ⟨_,h⟩⟩
  rw [ite_eq_right h,lo_zero] at a
  exact (nz a.symm).elim

theorem compile_test (h : Computes (bit X) p) (u : Enumerates p W) (b : Budget W) :
    ∃ e, Test X e ∧ ∀ j r, LevelOpen X e j r ↔ OpenAt W j r := by
  obtain ⟨z,c⟩ := Finite.compile h
  refine ⟨cp 0 z,fun j n => ?_,fun j r => ?_⟩
  · have sub : ∀ r, Seen X (cp 0 z) j n r → stage W j n r := by
      rintro r ⟨t,_,v,l,q⟩
      exact ⟨_,l,(cert_emits c u _ _).mpr ⟨t,v,rfl⟩,q⟩
    exact ll (stretch_mono _ (size_mono (seenR _ _ _ _) (stageR W j n) n sub)) (b j n)
  constructor
  · rintro ⟨t,v,q⟩
    exact ⟨_,(cert_emits c u _ _).mpr ⟨t,v,rfl⟩,q⟩
  rintro ⟨w,m,q⟩
  obtain ⟨t,d,rfl⟩ := (cert_emits c u _ _).mp m
  exact ⟨t,d,q⟩

theorem native_random (h : Random X r) : MartinLof X r := by
  intro p W v u b
  obtain ⟨e,t,c⟩ := compile_test v u b
  obtain ⟨j,q⟩ := h e t
  exact ⟨j,fun g => q ((c _ _).mpr g)⟩

end Oracle

def firstStream (U : Real M) (i : N M) :=
  if lo i = 0 then (if bit U (cp 0 (hi i)) = 0 then 0 else cp 1 (hi i)) else 0

theorem layerPC (h : TLe U X) : Computes (bit X) (firstStream U) := by
  open Computes in
    exact ident.left.ifz ((Computes.ap h ((kon 0).pair ident.right)).ifz
      (kon 0) ((kon 1).pair ident.right)) (kon 0)

theorem tagged_ne (w : N M) : (0 : N M) ≠ cp 1 w :=
  fun h => nz (anti (ll (cpL _ _) (.inl h.symm)) (zle _))

theorem layer_mark (u : Enumerates (firstStream U) W) (j w : N M) :
    Mark W j w ↔ j = 0 ∧ Mark U 0 w := by
  rw [u]
  simp only [firstStream,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,v⟩
    split at v
    · rename_i z
      split at v
      · exact (tagged_ne _ v).elim
      rename_i a
      have g := (cp_inj v).2
      subst w
      exact ⟨z,not_not.mp fun b => a (ite_eq_right b)⟩
    exact (tagged_ne _ v).elim
  rintro ⟨rfl,v⟩
  exact ⟨w,by rw [ite_eq_left rfl,bit_one.mpr v,ite_eq_right nz]⟩

theorem layer_budget (u : Enumerates (firstStream U) W) (h : Cap U 1 1) : Budget W := by
  intro j n
  by_cases e : j = 0
  · subst j
    have b : ∀ a, stage W 0 n a → stage U 0 n a := by
      rintro _ ⟨w,l,d,v⟩
      exact ⟨w,l,((layer_mark u _ _).mp d).2,v⟩
    exact ll (stretch_mono _ (size_mono (stageR W 0 n) (stageR U 0 n) n b)) (h n)
  have z : charge W j n = 0 := by
    apply Card.value
    apply Card.zero
    rintro _ ⟨_,_,_,_,d,_⟩
    exact e ((layer_mark u _ _).mp d).1
  rw [z,zero_stretch]
  exact zle _

theorem universal_first (x : Real M) :
    ∃ U W : Real M, TLe U x ∧ CE x U ∧ Cap U 1 1 ∧
      Computes (bit x) (firstStream U) ∧ Enumerates (firstStream U) W ∧ Budget W ∧
      (∀ r, OpenAt W 0 r ↔ OpenAt U 0 r) ∧
      (∀ (f : Fn M) (T : Real M), Computes (bit x) f → Enumerates f T →
        Budget T → ∀ r, AllOpen T r → OpenAt U 0 r) ∧
      ∀ r, ¬OpenAt U 0 r → MartinLof x r := by
  obtain ⟨U,t,_,c,b,h⟩ := first_layer x
  obtain ⟨W,d⟩ := represents (layerPC t).1
  have ok := fun r p => Oracle.native_random (h r p)
  refine ⟨U,W,t,c,b,layerPC t,d,layer_budget d b,fun r => ?_,?_,ok⟩
  · exact ⟨fun ⟨w,g,v⟩ => ⟨w,((layer_mark d _ _).mp g).2,v⟩,
      fun ⟨w,g,v⟩ => ⟨w,(layer_mark d _ _).mpr ⟨rfl,g⟩,v⟩⟩
  intro f T g a l r p
  apply Classical.byContradiction
  intro z
  obtain ⟨j,u⟩ := ok r z f T g a l
  exact u (p j)

/-- The same oracle X enumerates the universal layer and the run tests.
For each X-computable tree of positive fair mass, any survivor has a tail
in the literal body of the tree. -/
theorem native_layer_recurrence (X : Real M) :
    ∃ U : Real M, TLe U X ∧ CE X U ∧ Cap U 1 1 ∧
      ∀ r, ¬OpenAt U 0 r → MartinLof X r ∧
        ∀ T : Real M, TLe T X → ∀ d k, k < pow d → Cap (Exit.treeOpen T) d k →
          ∃ m, ∀ n, bit T (Cyl (Exit.tail r m) n) = 1 := by
  obtain ⟨U,_,t,c,b,_,_,_,_,_,z⟩ := universal_first X
  exact ⟨U,t,c,b,fun r v => ⟨z r v,fun _ u _ _ l h => Exit.tree_recurrence u l h (z r v)⟩⟩

end IU8114
