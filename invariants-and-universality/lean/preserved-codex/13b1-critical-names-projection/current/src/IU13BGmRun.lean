import IU13BGmFinite

/-! Coherence of actual finite runs gives runs of internal length omega.
Each coordinate set is obtained by a first-order instance of Separation. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}

theorem run.restrict (p : run M S H U V n x e u v) (s : M.sub i n) :
    run M S H U V i x e u v := fun j h => p j (s _ h)

theorem compatible_prefixes (p : run M S H U V n x e u v) (q : run M S H U V m x' e' u' v')
    (hn : M.mem n M.omega) (hm : M.mem m M.omega) (b : M.mem i n) (c : M.mem i m) :
    (M.mem i x ↔ M.mem i x') ∧ (M.mem i e ↔ M.mem i e') ∧
    (M.mem i u ↔ M.mem i u') ∧ (M.mem i v ↔ M.mem i v') := by
  have t := ord_mem M.omega_ord hn
  have si := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ b)
  have h := compare_runs (ord_mem M.omega_ord si)
    (p.restrict (sub_succ t b)) (q.restrict (sub_succ (ord_mem M.omega_ord hm) c))
  have l := (M.mem_succ i i).mpr (.inr rfl)
  exact ⟨h.1 _ l,h.2.1 _ l,h.2.2.1 _ l,h.2.2.2 _ l⟩

def real (M : ZFCModel.{u}) (x : M.obj) := M.mem x (M.power M.omega)

theorem full_run (M : ZFCModel.{u}) (S H U V : M.obj) :
    ∃ x e u v, real M x ∧ real M e ∧ real M u ∧ real M v ∧ run M S H U V M.omega x e u v := by
  let s := push M.omega (push S (push H (push U (M.env V))))
  obtain ⟨x,hx⟩ := M.cut M.omega s
    (fun z => ∃ n a b c d, M.mem n (z 1) ∧ M.mem (z 0) n ∧
      run M (z 2) (z 3) (z 4) (z 5) n a b c d ∧ M.mem (z 0) a)
    (by repeat first | apply run_def | apply D.some | apply D.atom | apply D.both)
  change ∀ i, M.mem i x ↔ M.mem i M.omega ∧ ∃ n a b c d, M.mem n M.omega ∧ M.mem i n ∧
    run M S H U V n a b c d ∧ M.mem i a at hx
  obtain ⟨e,he⟩ := M.cut M.omega s
    (fun z => ∃ n a b c d, M.mem n (z 1) ∧ M.mem (z 0) n ∧
      run M (z 2) (z 3) (z 4) (z 5) n a b c d ∧ M.mem (z 0) b)
    (by repeat first | apply run_def | apply D.some | apply D.atom | apply D.both)
  change ∀ i, M.mem i e ↔ M.mem i M.omega ∧ ∃ n a b c d, M.mem n M.omega ∧ M.mem i n ∧
    run M S H U V n a b c d ∧ M.mem i b at he
  obtain ⟨u,hu⟩ := M.cut M.omega s
    (fun z => ∃ n a b c d, M.mem n (z 1) ∧ M.mem (z 0) n ∧
      run M (z 2) (z 3) (z 4) (z 5) n a b c d ∧ M.mem (z 0) c)
    (by repeat first | apply run_def | apply D.some | apply D.atom | apply D.both)
  change ∀ i, M.mem i u ↔ M.mem i M.omega ∧ ∃ n a b c d, M.mem n M.omega ∧ M.mem i n ∧
    run M S H U V n a b c d ∧ M.mem i c at hu
  obtain ⟨v,hv⟩ := M.cut M.omega s
    (fun z => ∃ n a b c d, M.mem n (z 1) ∧ M.mem (z 0) n ∧
      run M (z 2) (z 3) (z 4) (z 5) n a b c d ∧ M.mem (z 0) d)
    (by repeat first | apply run_def | apply D.some | apply D.atom | apply D.both)
  change ∀ i, M.mem i v ↔ M.mem i M.omega ∧ ∃ n a b c d, M.mem n M.omega ∧ M.mem i n ∧
    run M S H U V n a b c d ∧ M.mem i d at hv
  refine ⟨x,e,u,v,
    (M.laws.power_spec _ _).mpr (fun _ l => ((hx _).mp l).1),
    (M.laws.power_spec _ _).mpr (fun _ l => ((he _).mp l).1),
    (M.laws.power_spec _ _).mpr (fun _ l => ((hu _).mp l).1),
    (M.laws.power_spec _ _).mpr (fun _ l => ((hv _).mp l).1),?_⟩
  intro i hi
  have hn := M.laws.infinity.1.2 _ hi
  obtain ⟨a,b,c,d,p⟩ := finite_run M S H U V _ hn
  have same_run : agree M (M.succ i) a b c d x e u v := by
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      rw [hx]
      constructor
      · exact fun t => ⟨M.omega_ord.1 _ hn _ hj,_,_,_,_,_,hn,hj,p,t⟩
      · rintro ⟨_,_,_,_,_,_,hm,q,r,t⟩
        exact (compatible_prefixes p r hn hm hj q).1.mpr t
    · intro j hj
      rw [he]
      constructor
      · exact fun t => ⟨M.omega_ord.1 _ hn _ hj,_,_,_,_,_,hn,hj,p,t⟩
      · rintro ⟨_,_,_,_,_,_,hm,q,r,t⟩
        exact (compatible_prefixes p r hn hm hj q).2.1.mpr t
    · intro j hj
      rw [hu]
      constructor
      · exact fun t => ⟨M.omega_ord.1 _ hn _ hj,_,_,_,_,_,hn,hj,p,t⟩
      · rintro ⟨_,_,_,_,_,_,hm,q,r,t⟩
        exact (compatible_prefixes p r hn hm hj q).2.2.1.mpr t
    · intro j hj
      rw [hv]
      constructor
      · exact fun t => ⟨M.omega_ord.1 _ hn _ hj,_,_,_,_,_,hn,hj,p,t⟩
      · rintro ⟨_,_,_,_,_,_,hm,q,r,t⟩
        exact (compatible_prefixes p r hn hm hj q).2.2.2.mpr t
  exact transfer (ord_mem M.omega_ord hn) p same_run _ ((M.mem_succ i i).mpr (.inr rfl))

end IU13B.ModelBT.Wadge
