/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PolynomialHeightPrefix

/-! # The certified 12,288-digit prime prefix through 131543 -/

namespace RokickiConstant.Height

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def blockValue1 : ℕ := 0x59a6b63356a7954b29b0ac7f2aaa6d19b84b4cf8b62aac95a14b4ea59db3e7c94c4959ec94b3aa6c938f115a4d397582ecea24ccd32dc393384eb7a60dd2b5372354ad1b79aa6e495552945aa73a6ae9e452cd2d79adc612b5995bb47651174e94f39aa2e7156a55144d4e4aa35c2fab63ccb5a6a492968a2ec3d8889b8ca916f
private theorem prefixStage1 : ValidPrefix 8195 (1027, blockValue1) :=
  validPrefix_step (len := 8192) validPrefix_start (by decide) (by decide +kernel)

private def blockValue2 : ℕ :=
  blockValue1 * 2 ^ 872 + 0x533225ba2e2cc1b27d4e8db17a43985caaa5b4f3624d3c6f694add70f7124e1b1c5ef65356c8dd71a871e25df5dc013b26f5a572898bd416604eda252c9ac83b36c567ed1c6cc534a62c559a9b2d4af22a5a9f4b2992332f8fbae486a8a9ab5467a36599f92d325b519bd8a4a4
private theorem prefixStage2 : ValidPrefix 16387 (1899, blockValue2) :=
  validPrefix_step (len := 8192) prefixStage1 (by decide) (by decide +kernel)

private def blockValue3 : ℕ :=
  blockValue2 * 2 ^ 825 + 0x12c54bc8b3f7cb75446bbb526c3b5392d312eed564685a3a44c38b84cc39c4ece8a54bb30973154d6a29d852b165792c2c2c91eb8b7a5e64367a9e965d64d735b2654896b979256f664c73f4845ac9da34f29299476f0b654dc519b2ab21c3510e96c14dc375897
private theorem prefixStage3 : ValidPrefix 24579 (2724, blockValue3) :=
  validPrefix_step (len := 8192) prefixStage2 (by decide) (by decide +kernel)

private def blockValue4 : ℕ :=
  blockValue3 * 2 ^ 787 + 0x3ec32397690a6b4c665796191aa3d54b7183d154b06db308a4d4aa135755d3bd998ac555b10ddb3e2ccf15eb32b5390b6ee2bac8f888d955a75df592d1c5a4ce8f4ea48b956dea09291a9154c55d5e93a768e04bae7b2aae9ab2ad62333453dc4e952
private theorem prefixStage4 : ValidPrefix 32771 (3511, blockValue4) :=
  validPrefix_step (len := 8192) prefixStage3 (by decide) (by decide +kernel)

private def blockValue5 : ℕ :=
  blockValue4 * 2 ^ 777 + 0x1c6d48ea1755fc9cb234628c72a4d6716997954b524f5575b4db6a65d2e0cdb7474cc929b2baecb8555863525267f9584d8566eaa27931094b8c4d74d5d99bce528d1c99924ac9d2f359337352c942f4f699ff61d54c38bbd410b39eeeca5f993b4
private theorem prefixStage5 : ValidPrefix 40963 (4288, blockValue5) :=
  validPrefix_step (len := 8192) prefixStage4 (by decide) (by decide +kernel)

private def blockValue6 : ℕ :=
  blockValue5 * 2 ^ 762 + 0xbc1464d492d7ad2973285e7499d4ca1cbcb633709545ba13a4d4e98ceb7a64d24c4c29a6239de63254339726e883f8df86d538a22ab055957315394b2bc552ed3d95b7f3a9102dcc4b26ab64b352a16a8cf08d5c7b0d0adacf0d3635b1b223
private theorem prefixStage6 : ValidPrefix 49155 (5050, blockValue6) :=
  validPrefix_step (len := 8192) prefixStage5 (by decide) (by decide +kernel)

private def blockValue7 : ℕ :=
  blockValue6 * 2 ^ 763 + 0x12e2dd239aaae3acfad6ab13b56b86ea5d6ff2094a47a90c9e66b45ce35ba5555849a5a48d0b8227bd2a62cd66c81216ad1c7a8a42e6c35f91c7897d92432e4ba3b914b08cf4ad39c5355651b328b3514dd2da4549756755b8c8a5930fad5b9
private theorem prefixStage7 : ValidPrefix 57347 (5813, blockValue7) :=
  validPrefix_step (len := 8192) prefixStage6 (by decide) (by decide +kernel)

private def blockValue8 : ℕ :=
  blockValue7 * 2 ^ 729 + 0x1516ce061d34d4e5c5593961b6d1554dc7443e552b3a9c296b612975db8e540ae91b149819b55c2aa8d1f62735b45df59b4d4568decb4d51fe725555dc5c2ab3ab5a6524bd52acbab4362829accddc6d4b09c6a2d538d73baa64b54
private theorem prefixStage8 : ValidPrefix 65539 (6542, blockValue8) :=
  validPrefix_step (len := 8192) prefixStage7 (by decide) (by decide +kernel)

private def blockValue9 : ℕ :=
  blockValue8 * 2 ^ 738 + 0x3b619a50deaa87b06c71a7a0c282e157d24320a74e6a41ee9fa5a6bb674f96756b15796f16ad67353b9361cf64c88b92b5977993610696a456dc152c895f16703257695e61dd089b0fbe154b4b0ea171ca77363c416e836eb0d532349
private theorem prefixStage9 : ValidPrefix 73731 (7280, blockValue9) :=
  validPrefix_step (len := 8192) prefixStage8 (by decide) (by decide +kernel)

private def blockValue10 : ℕ :=
  blockValue9 * 2 ^ 728 + 0xbed793cb50b65268a75372ece1b183085c329775168ece40a74f7aecab75ae576822b6ce901c66df2f51a9c6b7c8b49d316d159af28ae516b1117f751590cf49418c849a3ed76932ec36a53d4988d64a21da9a3abcc296d96382cd
private theorem prefixStage10 : ValidPrefix 81923 (8008, blockValue10) :=
  validPrefix_step (len := 8192) prefixStage9 (by decide) (by decide +kernel)

private def blockValue11 : ℕ :=
  blockValue10 * 2 ^ 718 + 0x15b17272e369176ae2acd66d97c076a72ad60e1221239754ddd7cc55365928d4d5ac868d27526e4d1bae4565746571966894529e1ae63710f8db04bd4ad39579798371720c85bd5b66196656884eb1304d4d4a778a3c969e9bb9
private theorem prefixStage11 : ValidPrefix 90115 (8726, blockValue11) :=
  validPrefix_step (len := 8192) prefixStage10 (by decide) (by decide +kernel)

private def blockValue12 : ℕ :=
  blockValue11 * 2 ^ 712 + 0x56df0d3479db5553b70a55749ac4c689b71348e48be2d3248e76e8e95a3446ab2a56ea5f2fd98c976f8a3d0e918676ab4b94678723267c78da5da25fe08535543570b0dac2878c44b696bcea34b556e54771716a1afea91731
private theorem prefixStage12 : ValidPrefix 98307 (9438, blockValue12) :=
  validPrefix_step (len := 8192) prefixStage11 (by decide) (by decide +kernel)

private def blockValue13 : ℕ :=
  blockValue12 * 2 ^ 712 + 0x3975bd46912892da49ac8ca2d1ade7b48c4e32f1249e276d2d6032dab4ce6496553bca583c8ca4cc567d5a2c2a1a23bf7a48992daed538d3709b8f51af522d71ed3cadaa9e4d64eb97f56ed39513c854b547cb4d954c6e9aa5
private theorem prefixStage13 : ValidPrefix 106499 (10150, blockValue13) :=
  validPrefix_step (len := 8192) prefixStage12 (by decide) (by decide +kernel)

private def blockValue14 : ℕ :=
  blockValue13 * 2 ^ 696 + 0x4e846f5ab60c096c72f0558e946d1dba2bbb5e3a2581d2e5b1ab5c265b4d2fa4a9e2a135ad55f64437cb6b15352a68dc335ba524fe08e32d695246acad22ba54f2573fc2fa7697960b8e882dae9978a8b24988eded4856
private theorem prefixStage14 : ValidPrefix 114691 (10846, blockValue14) :=
  validPrefix_step (len := 8192) prefixStage13 (by decide) (by decide +kernel)

private def blockValue15 : ℕ :=
  blockValue14 * 2 ^ 707 + 0x5015c211dad9ab596c8a6952f11db5556588eedf2aaeae5e2094dd6cd235cb3d4eb2a59298756446c65b033b726eb356f39b2a2b46aba3a5352b4caaee37a7a90bd3cd18ab723e2ab527b722bac4e528b4df6f948515a50d2
private theorem prefixStage15 : ValidPrefix 122883 (11553, blockValue15) :=
  validPrefix_step (len := 8192) prefixStage14 (by decide) (by decide +kernel)

private def blockValue16 : ℕ :=
  blockValue15 * 2 ^ 697 + 0x193559b19c4e9b726278e0f8c32d5649bce0512ca979771264d9ebf15e36da8cd46b9df78744434ea75c7aca6d55247794724ad5d561a2da2276c68927c64960f6b31150a42bc2924af09227b8efb2f5b788eab4a78d0b7
private theorem prefixStage16 : ValidPrefix 131075 (12250, blockValue16) :=
  validPrefix_step (len := 8192) prefixStage15 (by decide) (by decide +kernel)

/-- The integer encoded by the first 12,288 actual odd-prime bits. -/
def primePrefix12288 : ℕ :=
  blockValue16 * 2 ^ 38 + 0x12cb319247
private theorem prefixStage17 : ValidPrefix 131544 (12288, primePrefix12288) :=
  validPrefix_step (len := 469) prefixStage16 (by decide) (by decide +kernel)

/-- The interval from the first 12,288 original odd-prime digits, computed in the kernel. -/
theorem primePrefix12288_encloses :
    (primePrefix12288 : ℝ) / 2^12288 ≤ Real.rokickiConstant ∧
      Real.rokickiConstant ≤ (primePrefix12288+1 : ℕ)/(2:ℝ)^12288 :=
  prefix_encloses prefixStage17

#print axioms primePrefix12288_encloses

end RokickiConstant.Height
