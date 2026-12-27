import DouchaReserveTokens16410

/-! Exact finite prefix sets for the reserve, including the original
mass at zero and the one remaining last slot. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 95000000
set_option maxRecDepth 23000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def ReservePick (M : ZFCModel.{0}) (z one P E i x : M.obj) : Prop :=
  (∃ a, M.mem a P ∧ x = M.ordered z a) ∨
  ∃ a j u, M.mem a E ∧ M.mem j i ∧ u = M.ordered a j ∧ x = M.ordered one u

theorem dReservePick (M : ZFCModel.{0}) (z one P E i x : Nat) :
    M.D (fun e => ReservePick M (e z) (e one) (e P) (e E) (e i) (e x)) := by
  unfold ReservePick
  sets16410

def ReservePrefixAt (M : ZFCModel.{0}) (z one P E i S : M.obj) : Prop :=
  ∀ x, M.mem x S ↔ ReservePick M z one P E i x

abbrev ReservePrefix (M : ZFCModel.{0}) := ReservePrefixAt M M.empty M.one

theorem dReservePrefixAt (M : ZFCModel.{0}) (z one P E i S : Nat) :
    M.D (fun e => ReservePrefixAt M (e z) (e one) (e P) (e E) (e i) (e S)) := by
  unfold ReservePrefixAt ReservePick
  sets16410

theorem reserve_prefix_exists {P E V T i m : M.obj}
    (inside : M.sub i m) (hV : M.Product E m V) (hT : Tagged M P V T) :
    ∃ S, ReservePrefix M P E i S ∧ M.sub S T := by
  obtain ⟨S,rd⟩ := M.cut T (push M.empty (push M.one (push P (push E (M.env i)))))
    (fun e => ReservePick M (e 1) (e 2) (e 3) (e 4) (e 5) (e 0))
    (dReservePick M 1 2 3 4 5 0)
  change ∀ x, M.mem x S ↔ M.mem x T ∧ ReservePick M M.empty M.one P E i x at rd
  have toT (x : M.obj) (h : ReservePick M M.empty M.one P E i x) : M.mem x T := by
    rcases h with ⟨a,ap,e⟩|⟨a,j,u,ae,ji,rfl,h⟩
    · exact (hT _).mpr (.inl ⟨a,ap,e⟩)
    · exact (hT _).mpr (.inr ⟨_,(hV _).mpr ⟨a,j,ae,inside _ ji,rfl⟩,h⟩)
  exact ⟨S,fun x => (rd x).trans ⟨And.right,fun h => ⟨toT _ h,h⟩⟩,
    fun x sx => ((rd x).mp sx).1⟩

theorem reserve_prefix_unique {P E i S T : M.obj}
    (a : ReservePrefix M P E i S) (b : ReservePrefix M P E i T) : S = T :=
  M.laws.ext _ _ (fun x => (a x).trans (b x).symm)

theorem reserve_prefix_sub {P E i j S T : M.obj}
    (sub : M.sub i j) (a : ReservePrefix M P E i S) (b : ReservePrefix M P E j T) :
    M.sub S T := by
  intro x hx
  exact (b x).mpr (((a x).mp hx).imp id (fun ⟨u,v,w,h,v',e,f⟩ => ⟨u,v,w,h,sub _ v',e,f⟩))

theorem reserve_prefix_full {P E V T m : M.obj}
    (hV : M.Product E m V) (hT : Tagged M P V T) :
    ReservePrefix M P E m T := by
  intro x
  constructor
  · intro h
    rcases (hT x).mp h with ⟨a,ap,e⟩|⟨u,uv,e⟩
    · exact .inl ⟨a,ap,e⟩
    · obtain ⟨a,j,ae,jm,rfl⟩ := (hV u).mp uv
      exact .inr ⟨a,j,_,ae,jm,rfl,e⟩
  · rintro (⟨a,ap,e⟩|⟨a,j,u,ae,jm,rfl,e⟩)
    · exact (hT x).mpr (.inl ⟨a,ap,e⟩)
    · exact (hT x).mpr (.inr ⟨_,(hV _).mpr ⟨a,j,ae,jm,rfl⟩,e⟩)

theorem reserve_prefix_zero {P E S : M.obj}
    (h : ReservePrefix M P E M.empty S) : M.Equinum S P := by
  have tag : Tagged M P M.empty S := by
    intro x
    refine (h x).trans ⟨fun t => t.imp id (fun ⟨_,j,_,_,bad,_,_⟩ => (M.laws.empty_spec j bad).elim),?_⟩
    exact fun t => t.imp id (fun ⟨a,ae,_⟩ => (M.laws.empty_spec a ae).elim)
  exact zero_right_tag tag

theorem reserve_prefix_nonempty {P E i S : M.obj}
    (P0 : P ≠ M.empty) (h : ReservePrefix M P E i S) : S ≠ M.empty := by
  obtain ⟨a,ap⟩ := token_emem P0
  exact nonempty_set ((h _).mpr (.inl ⟨a,ap,rfl⟩))

theorem reserve_prefix_increment {P E k S T : M.obj}
    (a : ReservePrefix M P E k S) (b : ReservePrefix M P E (M.succ k) T) :
    ∀ x, M.mem x T ↔ M.mem x S ∨ ∃ u, M.mem u E ∧ x = M.ordered M.one (M.ordered u k) := by
  intro x
  constructor
  · intro h
    rcases (b x).mp h with first|⟨u,j,w,ue,jk,rfl,e⟩
    · exact .inl ((a x).mpr (.inl first))
    · rcases (M.mem_succ _ _).mp jk with m|eq
      · exact .inl ((a x).mpr (.inr ⟨u,j,_,ue,m,rfl,e⟩))
      · exact .inr ⟨u,ue,eq ▸ e⟩
  · rintro (xs|⟨u,ue,e⟩)
    · rcases (a x).mp xs with first|⟨u,j,w,ue,jk,w',e⟩
      · exact (b x).mpr (.inl first)
      · exact (b x).mpr (.inr ⟨u,j,w,ue,(M.mem_succ _ _).mpr (.inl jk),w',e⟩)
    · exact (b x).mpr (.inr ⟨u,k,_,ue,(M.mem_succ _ _).mpr (.inr rfl),rfl,e⟩)

theorem reserve_prefix_spare_strict {P E i j S T : M.obj}
    (jω : M.mem j M.omega) (ij : M.mem i j) (E0 : E ≠ M.empty) (fT : FiniteSet M T)
    (a : ReservePrefix M P E i S) (b : ReservePrefix M P E j T) : StrictCard M S T := by
  obtain ⟨u,ue⟩ := token_emem E0
  let x := M.ordered M.one (M.ordered u i)
  have xt := (b x).mpr (.inr ⟨u,i,_,ue,ij,rfl,rfl⟩)
  have no : ¬M.mem x S := by
    intro xs
    rcases (a x).mp xs with ⟨v,vp,l⟩|⟨v,k,w,ve,ki,rfl,l⟩
    · exact (M.succ_ne _ (ordered_inj l).1)
    · exact not_self M _ (((ordered_inj (ordered_inj l).2).2).symm ▸ ki)
  exact strict_card_from_omission fT (reserve_prefix_sub (M.omega_ord.2.1 _ jω _ ij) a b)
    xt no (M.refl_bound _)

end IU16410.DouchaMixed
