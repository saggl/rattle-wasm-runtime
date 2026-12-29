-- SPDX-License-Identifier: Apache-2.0
import ProcessorCoverage
open ProcessorCoverage

example : scan Heap_code.length Heap_code = (348,89,.decode) :=
  checked_Heap_code
