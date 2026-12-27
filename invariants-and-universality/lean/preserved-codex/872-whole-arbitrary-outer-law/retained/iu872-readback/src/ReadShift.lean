import ReadEdited

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

def EditAt (K c x t : V) := M.E t K ∧ ∃ n b, M.Enc h.pairTable n b c ∧ h.Label n t b ∧
  ∀ j, M.E j M.N → ¬ M.E j n → ∀ a, M.App x j a ↔ M.App t j a

variable {c : V}

theorem edit_serial (ck : h.ClosedIn K) (e : Edited (M:=M) K x) :
    ∃ c t, M.E c M.N ∧ h.EditAt K c x t := by
  obtain ⟨n,t,hn,tk,d⟩ := e
  obtain ⟨b,hb,l⟩ := h.label_exists hn (ck.1 _ tk)
  obtain ⟨c,hc,enc,_⟩ := h.pair_table_total hn hb
  exact ⟨c,t,hc,tk,n,b,enc,l,d⟩

theorem edit_same (ck : h.ClosedIn K) (e : h.EditAt K c x t) (f : h.EditAt K c y u)
    (hm : M.E m M.N) (s : M.Same m x y) : M.Same m t u := by
  obtain ⟨tk,n,b,d,l,a⟩ := e
  obtain ⟨uk,n',b',d',l',a'⟩ := f
  obtain ⟨rfl,rfl⟩ := h.enc_inj d d'
  intro j hj v
  by_cases jn : M.E j n
  · exact h.label_same (ck.1 _ tk) (ck.1 _ uk) l l' j jn v
  have h' := (h.nat_props hm).1 _ hj
  exact (a j h' jn v).symm.trans ((s j hj v).trans (a' j h' jn v))

theorem edits_closed (ck : h.ClosedIn K)
    (e : ∀ x, M.E x B ↔ M.E x h.tape ∧ ∃ t, h.EditAt K c x t) :
    h.ClosedIn B := by
  refine ⟨fun _ a => ((e _).mp a).1,?_⟩
  intro x hx no
  obtain ⟨D,_,ed⟩ := h.graph M.N K
    (fun m t => ∃ y, M.E y h.tape ∧ M.Same m x y ∧ h.EditAt K c y t)
    (by unfold EditAt Label DigitsRel Enc Same; zf_form)
  apply Classical.byContradiction
  intro bad
  have ex (m) (hm : M.E m M.N) : ∃ t, M.App D m t := by
    apply Classical.byContradiction
    intro miss
    apply bad
    refine ⟨m,hm,?_⟩
    intro y hy s yb
    obtain ⟨_,t,d⟩ := (e _).mp yb
    exact miss ⟨t,(ed _ _).mpr ⟨hm,d.1,y,hy,s,d⟩⟩
  obtain ⟨t,ht,late⟩ := h.dyadic_compact_tape D
    (fun _ _ a => ck.1 _ ((ed _ _).mp a).2.1) ex
  have tk : M.E t K := by
    apply Classical.byContradiction
    intro f
    obtain ⟨n,hn,out⟩ := ck.2 t ht f
    obtain ⟨_,u,_,_,d,s⟩ := late _ hn _ hn
    have uk := ((ed _ _).mp d).2.1
    exact out u (ck.1 _ uk) s uk
  obtain ⟨_,d⟩ := ex _ h.ind.1
  obtain ⟨_,_,_,_,_,_,n,b,enc,_⟩ := (ed _ _).mp d
  have hn := ((h.pairTable_spec _ _ _).mp enc).1
  apply no
  refine (e _).mpr ⟨hx,t,tk,n,b,enc,?_,?_⟩
  · obtain ⟨_,_,_,_,a,s⟩ := late _ hn _ hn
    obtain ⟨_,_,_,_,_,_,_,_,enc',l,_⟩ := (ed _ _).mp a
    obtain ⟨rfl,rfl⟩ := h.enc_inj enc enc'
    refine ⟨l.1,?_⟩
    intro j hj
    obtain ⟨i,v,d',p,g⟩ := l.2 j hj
    exact ⟨i,v,d',p,(s _ hj _).mpr g⟩
  · intro j hj jn v
    have hs := h.ind.2 _ hj
    obtain ⟨_,_,_,le,a,s⟩ := late _ hs _ hs
    obtain ⟨_,_,_,_,xy,_,_,_,enc',_,off⟩ := (ed _ _).mp a
    obtain ⟨rfl,rfl⟩ := h.enc_inj enc enc'
    exact (xy _ (le _ h.ord_next) v).trans ((off _ hj jn v).trans (s _ h.ord_next v).symm)

def EditGraph (K B : V) := ∀ c x, M.App B c x ↔
  M.E c M.N ∧ M.E x h.tape ∧ ∃ t, h.EditAt K c x t

theorem edit_graph (K : V) : ∃ B, h.EditGraph K B := by
  obtain ⟨B,_,e⟩ := h.graph M.N h.tape (fun c x => ∃ t, h.EditAt K c x t)
    (by unfold EditAt Enc Label DigitsRel; zf_form)
  exact ⟨B,e⟩

end
end IU872.ZF.Ops.Model

