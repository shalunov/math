import YuLusin

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

open Program

def Full (M : Model.{u}) (A : M.obj) :=
  ∃ D, M.sub D (M.power M.omega) ∧ (∀ r : Real M, M.mem r.v D ↔ ¬M.mem r.v A) ∧ FairNull M D

def ConeLaw (f : Real M → Real M) :=
  ∀ A, M.sub A (M.power M.omega) → Coded (cant M) (fun r => M.mem r.v A) →
    (∀ r s : Real M, degree r = degree s → (M.mem r.v A ↔ M.mem s.v A)) →
    ((∃ c : Real M, ∀ x, TLe c x → M.mem (f x).v A) ↔ Full M A)

def BTest (M : Model.{u}) :=
  ∃ f : Real M → Real M, RealMap f ∧ Invariant f ∧ ConeLaw f
def Yu (M : Model.{u}) :=
  ∃ g : Real M → Real M, RealMap g ∧ Invariant g ∧ ∀ x, MartinLof x (g x)

def Positive (P : Real M → Prop) :=
  ¬ ∀ k : N M, ∃ U : Real M, Cap U (S k) 1 ∧ ∀ y, P y → OpenAt U 0 y

theorem cap_add {U V : Real M} {k a b : N M} (u : Cap U k a) (v : Cap V k b) :
    ∃ W, Cap W k (plus a b) ∧ ∀ r, OpenAt W 0 r ↔ OpenAt U 0 r ∨ OpenAt V 0 r := by
  let t := (Num.norm (IU823FO.V.root M)).hi
  obtain ⟨W,w⟩ := mark_set (fun _ i => Mark U 0 i ∨ Mark V 0 i)
    ((markD (RV.const U) (Num.const _) t).or (markD (RV.const V) (Num.const _) t))
  refine ⟨W,fun n => ?_,fun r => ?_⟩
  · have m : charge W 0 n ≤ plus (charge U 0 n) (charge V 0 n) := by
      apply union_count (hit_count _ _ _) (hit_count _ _ _) (hit_count _ _ _)
        (hit_pred _ _ _) (hit_pred _ _ _)
      rintro _ ⟨r,rfl,i,l,z,c⟩
      exact ((w _ _).mp z).elim (fun g => .inl ⟨r,rfl,i,l,g,c⟩)
        fun g => .inr ⟨r,rfl,i,l,g,c⟩
    apply ll (stretch_mono k m)
    rw [stretch_add,stretch_add]
    exact sum_mono (u n) (v n)
  constructor
  · rintro ⟨i,m,c⟩
    exact ((w _ _).mp m).elim (fun p => .inl ⟨_,p,c⟩) (fun p => .inr ⟨_,p,c⟩)
  rintro (⟨i,m,c⟩|⟨i,m,c⟩)
  · exact ⟨i,(w _ _).mpr (.inl m),c⟩
  exact ⟨i,(w _ _).mpr (.inr m),c⟩

theorem positive_random (x : Real M) : Positive (MartinLof x) := by
  intro e
  obtain ⟨U,h,m⟩ := e 1
  obtain ⟨V,t,r⟩ := Oracle.cover x (S 1)
  obtain ⟨W,p,g⟩ := cap_add h t
  obtain ⟨y,a⟩ := survivor (trans (next _) (three_quarters M)) p
  exact a ((g y).mpr ((em _).elim (fun z => .inl (m y z)) (fun z => .inr (r y z))))

def FamilyOf (f : Real M → Real M) (F : M.obj) :=
  ∀ z, M.mem z F ↔ ∃ a r : Real M, z = M.ordered (degree a) r.v ∧ degree (f a) = degree r

theorem borel_client (dc : DC M) {f : Real M → Real M}
    (h : RealMap f) (d : Invariant f) (law : ConeLaw f) :
    (∃ c, RealMap (candidate f c) ∧ Invariant (candidate f c) ∧
      (∀ x, MartinLof x (candidate f c x)) ∧
      HasEvaluation (sq M) (fun p => candidate f c p.1 = p.2)) ∨
    ∃ F, FamilyOf f F ∧ BorelIncidence M F ∧ Sections M F ∧
      (∃ G H, LN.Enumeration (Witnesses M F) G H) ∧ ¬Decided M F (S 1) (ev 1) := by
  rcases native_obstruction h.1 d with ⟨c,_,k,g⟩|⟨U,A,D,_,a,b,v,u,e,w,_,q⟩|⟨F,p,t,m⟩
  · exact .inl ⟨c,candidate_map dc h c,k,fun x => (g x).2.1,first_program_graph dc h c⟩
  · have j : Coded (cant M) (fun r => M.mem r.v A) :=
      coded_congr _ (saturation_code dc U) (fun r => (v r).trans (saturation_enumeration U r).symm)
    exact (q ((law A a j u).mpr ⟨D,b,e,w⟩)).elim
  obtain ⟨l,n,s⟩ := incidence dc h t
  exact .inr ⟨F,p,l,n,s,m⟩

theorem fixed_client (dc : DC M) {f : Real M → Real M} (h : RealMap f)
    (d : Invariant f) (law : ConeLaw f) {F : M.obj} (a : FamilyOf f F)
    (w : Decided M F (S 1) (ev 1)) : Yu M := by
  rcases borel_client dc h d law with ⟨c,u,k,r,_⟩|⟨G,e,_,_,_,v⟩
  · exact ⟨_,u,k,r⟩
  have l : F = G := M.ext _ _ fun z => (a z).trans (e z).symm
  exact (v (l ▸ w)).elim

end IU8114.Transport
