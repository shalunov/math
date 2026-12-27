import IU862BridgeBase

open IU16410 IU823FO IU882
noncomputable section
namespace IU862.Native.Bridge
universe u
open IU822Internal
variable {M : Model.{u}}

open IU862.Native.Arithmetic IU862.Native.Iteration

theorem app_val {f X : M.obj} (g : Maps M X M.omega f) {i : N M} (hi : M.mem i.v X)
    {y : M.obj} : app f i.v y ↔ y = (val M f i).v := by
  let z : N M := ⟨_, g.2 _ hi⟩
  have e : val M f i = z := asN_v z
  rw [e,app_read g,and_iff_right hi]

theorem finite_values (n : N M) (t : N M → N M)
    (d : Num (base M) (fun x => t (asN M x))) :
    ∃ f, graph f n.v M.omega ∧ ∀ i : N M, i < n → app f i.v (t i).v := by
  obtain ⟨f,g,e⟩ := IU882.realize n.v M.omega _ d.v (fun _ _ => N.ok _)
  refine ⟨f,graph_iff.mpr g,fun i hi => (app_read g).mpr ⟨hi,?_⟩⟩
  rw [e i.v hi, asN_v]

theorem add_iff (a b : N M) {c : M.obj} :
    add a.v b.v c ↔ c = (plus a b).v := by
  constructor
  · rintro ⟨w,n,e,f,hw,_,_,_,hn,he,g,h₀,hb,hs⟩
    obtain rfl := omega_iff.mp hw
    obtain rfl := succ_iff.mp hn
    obtain rfl := zero_iff.mp he
    have G := graph_iff.mp g
    have tr : IU823FO.Trace a (fun _ j => S j) b f := by
      refine ⟨N.ext ((app_val G (i := 0) (ltS.mpr (zle b))).mp h₀).symm, ?_⟩
      intro i hi
      obtain ⟨j,x,y,hj,hx,hy,h⟩ := hs i.v hi
      obtain rfl := succ_iff.mp hj
      rw [(app_val G (i := i) (ltS.mpr (.inr hi))).mp hx,
          (app_val G (i := S i) (ltS.mpr (Sle.mpr hi))).mp hy] at h
      exact N.ext (succ_iff.mp h)
    rw [(app_val G (i := b) (IU823FO.next b)).mp hb]
    exact congrArg N.v tr.unique.symm
  · rintro rfl
    obtain ⟨f,g,w⟩ := finite_values (S b) (plus a) ((Num.const a).add (Num.norm (V.root M)))
    refine ⟨M.omega,(S b).v,M.empty,f,native_omega M,a.ok,b.ok,(plus a b).ok,
      succ_iff.mpr rfl,zero_iff.mpr rfl,g,?_,w b (IU823FO.next b),?_⟩
    · have h := w 0 (ltS.mpr (zle b))
      rw [show plus a 0 = a from iter_zero a stS] at h
      exact h
    · intro x hx
      let i : N M := ⟨x,nat_sub_omega b x hx⟩
      refine ⟨(S i).v,_,_,succ_iff.mpr rfl,w i (ltS.mpr (.inr hx)),
        w (S i) (ltS.mpr (Sle.mpr hx)),succ_iff.mpr ?_⟩
      exact congrArg N.v (iter_succ a stS i)

theorem mul_iff (a b : N M) {c : M.obj} :
    mul a.v b.v c ↔ c = (times a b).v := by
  constructor
  · rintro ⟨w,n,e,f,hw,_,_,_,hn,he,g,h₀,hb,hs⟩
    obtain rfl := omega_iff.mp hw
    obtain rfl := succ_iff.mp hn
    obtain rfl := zero_iff.mp he
    have G := graph_iff.mp g
    have tr : IU823FO.Trace 0 (fun _ j => plus j a) b f := by
      refine ⟨N.ext ((app_val G (i := 0) (ltS.mpr (zle b))).mp h₀).symm, ?_⟩
      intro i hi
      obtain ⟨j,x,y,hj,hx,hy,h⟩ := hs i.v hi
      obtain rfl := succ_iff.mp hj
      rw [(app_val G (i := i) (ltS.mpr (.inr hi))).mp hx,
          (app_val G (i := S i) (ltS.mpr (Sle.mpr hi))).mp hy] at h
      exact N.ext ((add_iff _ _).mp h)
    rw [(app_val G (i := b) (IU823FO.next b)).mp hb]
    exact congrArg N.v tr.unique.symm
  · rintro rfl
    obtain ⟨f,g,w⟩ := finite_values (S b) (times a) (numTimes (Num.const a) (Num.norm (V.root M)))
    refine ⟨M.omega,(S b).v,M.empty,f,native_omega M,a.ok,b.ok,(times a b).ok,
      succ_iff.mpr rfl,zero_iff.mpr rfl,g,?_,w b (IU823FO.next b),?_⟩
    · have h := w 0 (ltS.mpr (zle b))
      rw [show times a 0 = 0 from iter_zero 0 (step_times a)] at h
      exact h
    · intro x hx
      let i : N M := ⟨x,nat_sub_omega b x hx⟩
      refine ⟨(S i).v,_,_,succ_iff.mpr rfl,w i (ltS.mpr (.inr hx)),
        w (S i) (ltS.mpr (Sle.mpr hx)),(add_iff _ _).mpr ?_⟩
      exact congrArg N.v (mul_succ a i)

end IU862.Native.Bridge
end
