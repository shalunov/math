import IU222Unordered
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I J i j a r : M.obj}

/-- Add I itself as a fresh tag. Foundation gives I ∉ I even when the
    external membership relation of M is ill-founded. -/
def extended (M : Model.{u}) (I : M.obj) := M.sUnion (M.pair I (single M I))

theorem fresh (M : Model.{u}) (I : M.obj) : ¬ M.mem I I := by
  intro h
  obtain ⟨b,hb,e⟩ := M.foundation (single M I)
    (fun z => M.empty_spec I (z ▸ (single_mem (i:=I) (M:=M)).mpr rfl))
  obtain rfl := single_mem.mp hb
  exact e _ h hb

theorem ext_mem (M : Model.{u}) (I j : M.obj) :
    M.mem j (extended M I) ↔ M.mem j I ∨ j = I := by
  rw [extended,M.union_spec]
  constructor
  · rintro ⟨z,h,hj⟩
    rcases (M.pair_spec _ _ _).mp h with rfl|rfl
    · exact .inl hj
    · exact .inr (single_mem.mp hj)
  · rintro (h|h)
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),single_mem.mpr h⟩

theorem extends_rows (M : Model.{u}) (I : M.obj) : M.sub I (extended M I) :=
  fun _ h => (ext_mem _ _ _).mpr (.inl h)
theorem comp_ext (M : Model.{u}) (I : M.obj) : Complement M (extended M I) I (single M I) := by
  intro z
  rw [single_mem,ext_mem]
  exact ⟨by rintro rfl; exact ⟨.inr rfl,fresh _ _⟩,fun h => h.1.resolve_left h.2⟩

theorem ext_countable (c : CountableIn M I) : CountableIn M (extended M I) := by
  obtain ⟨f,p,q⟩ := c
  let code := fun z => if z=I then (0 : N M) else S (asN M (read M f z))
  have d : V (base M) (fun z => (code z).v) := by apply Num.v; unfold code; fu
  have e (z) (h : M.mem z (extended M I)) := array_read (array_spec d) h
  refine ⟨array M (extended M I) (fun z => (code z).v),fun z h => ?_,?_⟩
  · exact (e z h).symm ▸ (code z).ok
  intro j k hj hk a
  have b := N.ext ((e _ hj).symm.trans (a.trans (e _ hk)))
  unfold code at b
  by_cases l : j=I
  · rw [ite_eq_left l] at b
    by_cases r : k=I
    · exact l.trans r.symm
    · rw [ite_eq_right r] at b; exact (sn _ b.symm).elim
  rw [ite_eq_right l] at b
  by_cases r : k=I
  · rw [ite_eq_left r] at b; exact (sn _ b).elim
  rw [ite_eq_right r] at b
  have u := ((ext_mem _ _ _).mp hj).resolve_right l
  have v := ((ext_mem _ _ _).mp hk).resolve_right r
  exact q j k u v (by simpa only [asN,p _ u,p _ v,dite_eq_left] using congrArg N.v (injS b))

/-- Pull a cylinder budget through an internal injection of rows, without
    changing a single length or payment string. -/
theorem transport_null {E : M.obj → Prop} (h : Null M J E)
    (p : M.obj → M.obj) (s : M.obj → M.obj)
    (ins : ∀ r, Rows M I r → Rows M J (s r))
    (f : M.obj) (hf : ∀ j, M.mem j J → read M f j = p j)
    (sub : ∀ j, M.mem j J → M.mem (p j) I)
    (inj : ∀ i j, M.mem i J → M.mem j J → p i = p j → i = j)
    (ag : ∀ r j, M.mem j J → row M (s r) j = row M r (p j)) :
    Null M I (fun r => E (s r)) := by
  intro k
  obtain ⟨a,l,w,u,t,x,b,v,g⟩ := h k
  obtain ⟨y,e⟩ := seq_exists M (f:=fun i => read M f (read M u i.v)) (by fo)
  have get (j) (hj : M.mem (N.v j) a) (n) (hn : n < val M l j) :
      read M y (cp j n).v = p (read M u (cp j n).v) :=
    (e _).trans (hf _ ((v _ hj).1 n hn))
  refine ⟨a,l,w,y,t,x,b,fun j hj => ⟨?_,?_⟩,?_⟩
  · intro n hn
    rw [get j hj n hn]
    exact sub _ ((v _ hj).1 n hn)
  · intro n m hn hm eq et
    rw [get j hj n hn,get j hj m hm] at eq
    exact (v _ hj).2 n m hn hm (inj _ _ ((v _ hj).1 n hn) ((v _ hj).1 m hm) eq) et
  · intro r hr he
    obtain ⟨j,hj,hx⟩ := g _ (ins _ hr) he
    refine ⟨j,hj,fun n hn => ?_⟩
    rw [get j hj n hn,← ag _ _ ((v _ hj).1 n hn)]
    exact hx n hn

def replaceRow (M : Model.{u}) (I i r : M.obj) :=
  redraw M I (restrict M I r) i (row M r I)

theorem replace_at (hj : M.mem j I) (r i : M.obj) :
    row M (replaceRow M I i r) j = row M r (if j=i then I else j) := by
  rw [replaceRow,redraw_at hj,restrict_at hj]
  split <;> rfl

theorem new_typical {P : M.obj → Prop} (h : Typical M I P) (i : M.obj) :
    Typical M (extended M I) (fun r => P (replaceRow M I i r)) := by
  let p := fun j => if j=i then I else j
  have d : V (base M) p := by unfold p; fu
  apply transport_null h p _ (fun _ _ => redrawn _ _ _ _ _) (array M I p)
    (fun _ hj => array_read (array_spec d) hj)
  · intro j hj
    apply (ext_mem _ _ _).mpr
    unfold p; split
    · exact .inr rfl
    · exact .inl hj
  · intro j k hj hk e
    unfold p at e
    split at e <;> split at e
    · exact Eq.trans (by assumption) (Eq.symm (by assumption))
    · exact (fresh M I (e.symm ▸ hk)).elim
    · exact (fresh M I (e ▸ hj)).elim
    · exact e
  · exact fun _ _ hj => replace_at hj _ _

theorem old_typical {P : M.obj → Prop} (h : Typical M I P) :
    Typical M (extended M I) (fun r => P (restrict M I r)) := pull_null (extends_rows _ _) h

end IU222FO
